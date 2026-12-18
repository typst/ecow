use core::fmt::{self, Debug, Formatter};
use core::hash::{Hash, Hasher};
use core::mem::ManuallyDrop;
use core::ops::{Deref, DerefMut, Range, RangeBounds};
use core::ptr::{self, NonNull};

#[cfg(not(feature = "std"))]
use alloc::vec::Vec;

use crate::vec::{Drain, Splice};
use crate::vendor::slice;
use crate::{vec::out_of_bounds, EcoVec};

/// Create a new [`EcoVec`] with the given elements.
/// ```
/// # use ecow::eco_vec;
/// assert_eq!(eco_vec![1; 4], [1; 4]);
/// assert_eq!(eco_vec![1, 2, 3], [1, 2, 3]);
/// ```
#[macro_export]
macro_rules! unique_eco_vec {
    () => { $crate::EcoVec::new() };
    ($elem:expr; $n:expr) => { $crate::vec::UniqueEcoVec::from_elem($elem, $n) };
    ($($value:expr),+ $(,)?) => { $crate::vec::UniqueEcoVec::from([$($value),+]) };
}

/// An [`EcoVec`] variant that is guaranteed to be the only reference to the
/// allocation.
///
/// It can be mutated more efficiently than `EcoVec` because mutations do not
/// perform atomic operations.
#[repr(transparent)]
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct UniqueEcoVec<T> {
    /// This `EcoVec` must always have a reference count of `1`.
    inner: ManuallyDrop<EcoVec<T>>,
}

impl<T> UniqueEcoVec<T> {
    /// Creates a new, empty vector.
    ///
    /// This does not allocate.
    #[inline]
    pub const fn new() -> Self {
        // Safety:
        // `inner` must be unique because it was just created.
        unsafe { EcoVec::new().into_unique_unchecked() }
    }

    #[inline]
    pub(crate) const unsafe fn new_unchecked(inner: EcoVec<T>) -> Self {
        Self { inner: ManuallyDrop::new(inner) }
    }

    /// Creates a new, empty vector with at least the specified capacity.
    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        // Safety:
        // `inner` must be unique because it was just created.
        unsafe { EcoVec::with_capacity(capacity).into_unique_unchecked() }
    }

    /// Creates a new vector with `n` copies of `value`.
    pub fn from_elem(value: T, n: usize) -> Self
    where
        T: Clone,
    {
        let mut vec = Self::with_capacity(n);
        for _ in 0..n {
            // Safety: we just called `EcoVec::with_capacity()`
            unsafe { vec.inner.push_unchecked(value.clone()) }
        }
        vec
    }

    /// Reserves space for at least `additional` more elements.
    ///
    /// Guarantees that the resulting vector has space for `additional`
    /// more elements.
    pub fn reserve(&mut self, additional: usize) {
        let capacity = self.inner.capacity();
        let target = self.inner.reserve_target(capacity, additional);

        if target > capacity {
            unsafe {
                // Safety:
                // - The reference count is `1` because of `make_unique`.
                // - The `target` capacity is greater than the current capacity
                //   because `additional > 0`.
                self.inner.grow(target);
            }
        }
    }

    /// Adds a value at the end of the vector.
    #[inline]
    pub fn push(&mut self, value: T) {
        self.reserve((self.inner.len == self.inner.capacity()) as usize);

        unsafe {
            // Safety:
            // - The `reserve` call ensures that the length is less than the
            //   capacity.
            // - The reference count is `1` as an invariant of this type.
            self.inner.push_unchecked(value);
        }
    }

    /// Removes the last element from a vector and returns it, or `None` if the
    /// vector is empty.
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        if self.inner.is_empty() {
            return None;
        }

        unsafe {
            // Safety:
            // - This is not empty because `is_empty` returned `false`.
            // - The reference count is `1` as an invariant of this type.
            Some(self.inner.pop_unchecked())
        }
    }

    /// Inserts an element at an `index` within the vector, shifting all
    /// elements after it to the right.
    ///
    /// Panics if `index > len`.
    #[inline]
    pub fn insert(&mut self, index: usize, value: T) {
        if index > self.inner.len {
            out_of_bounds(index, self.inner.len);
        }

        self.reserve((self.inner.len == self.inner.capacity()) as usize);

        unsafe {
            // Safety:
            // - Due to the bounds check above, `index <= len`
            // - Due to the reserve check, `len < capacity`.
            // - The reference count is `1` as an invariant of this type.
            self.inner.insert_unchecked(index, value);
        }
    }

    /// Removes and returns the element at position `index` within the vector,
    /// shifting all elements after it to the left.
    ///
    /// Clones the vector if its reference count is larger than 1.
    ///
    /// Panics if `index >= len`.
    pub fn remove(&mut self, index: usize) -> T {
        if index >= self.inner.len {
            out_of_bounds(index, self.inner.len);
        }

        // Safety:
        // - The reference count is `1` as an invariant of this type.
        unsafe { self.inner.remove_unchecked(index) }
    }

    /// Retains only the elements specified by the predicate.
    pub fn retain<F>(&mut self, mut f: F)
    where
        F: FnMut(&mut T) -> bool,
    {
        // Modified from: https://github.com/servo/rust-smallvec
        // Copyright (c) 2018 The Servo Project Developers
        let len = self.inner.len;
        let values = self.as_mut_slice();

        let mut del = 0;
        for i in 0..len {
            if !f(&mut values[i]) {
                del += 1;
            } else if del > 0 {
                values.swap(i - del, i);
            }
        }

        if del > 0 {
            self.truncate(len - del);
        }
    }

    /// Converts this vector into a reference-counted [`EcoVec<T>`].
    #[inline]
    pub fn share(self) -> EcoVec<T> {
        let mut this = ManuallyDrop::new(self);
        unsafe {
            // Safety:
            // `self` has already been moved into a `ManuallyDrop`, so the
            // destructor won't run and drop `inner` a second time.
            ManuallyDrop::take(&mut this.inner)
        }
    }

    /// Returns `true` if the vector contains no elements.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.inner.len == 0
    }

    /// The number of elements in the vector.
    #[inline]
    pub fn len(&self) -> usize {
        self.inner.len
    }

    /// How many elements the vector's backing allocation can hold.
    ///
    /// Even if `len < capacity`, pushing into the vector may still
    /// allocate if the reference count is larger than one.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.inner.capacity()
    }

    /// Extracts a slice containing the entire vector.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.inner.as_slice()
    }

    /// Extracts a mutable slice containing the entire vector.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        // Safety:
        // - The reference count is `1` as an invariant of this type.
        // - For more details, see `EcoVec::as_slice()`.
        unsafe { core::slice::from_raw_parts_mut(self.inner.data_mut(), self.inner.len) }
    }

    /// Removes all values from the vector.
    pub fn clear(&mut self) {
        unsafe {
            // Safety:
            // - The reference count is `1` as an invariant of this type.
            self.inner.clear_unchecked();
        }
    }

    /// Clones and pushes all elements in a slice to the vector.
    pub fn extend_from_slice(&mut self, slice: &[T])
    where
        T: Clone,
    {
        unsafe {
            // Safety: Slice's Iter implements `TrustedLen`.
            self.extend_from_trusted(slice.iter().cloned());
        }
    }

    /// Pushes all elements in a trusted-len iterator to the vector.
    ///
    /// # Safety
    /// We can't use `TrustedLen` because it is unstable. Still, the
    /// `ExactSizeIterator::len` must return the exact length of the iterator
    /// for this to be safe.
    pub unsafe fn extend_from_trusted<I>(&mut self, iter: I)
    where
        I: IntoIterator<Item = T>,
        I::IntoIter: ExactSizeIterator,
    {
        let iter = iter.into_iter();
        let count = iter.len();

        if count == 0 {
            return;
        }

        self.reserve(count);

        for value in iter {
            // Safety:
            // - The reference count is `1` because of `reserve`.
            // - `self.len < self.capacity()` because we reserved space for
            //   `iter.len()` more elements.
            unsafe {
                self.inner.push_unchecked(value);
            }
        }
    }

    /// Removes the subslice indicated by the given range from the vector,
    /// returning a double-ended iterator over the removed subslice.
    pub fn drain<R>(&mut self, range: R) -> Drain<'_, T>
    where
        R: RangeBounds<usize>,
    {
        // Adapted from Rust's `Vec::drain` function (MIT).
        // Copyright (c) The Rust Project Contributors
        // See NOTICE for full attribution.

        // Memory safety
        //
        // When the Drain is first created, it shortens the length of
        // the source vector to make sure no uninitialized or moved-from elements
        // are accessible at all if the Drain's destructor never gets to run.
        //
        // Drain will ptr::read out the values to remove.
        // When finished, remaining tail of the vec is copied back to cover
        // the hole, and the vector length is restored to the new length.
        //
        let len = self.len();
        let Range { start, end } = slice::range(range, ..len);

        unsafe {
            // set self.vec length's to start, to be safe in case Drain is leaked
            self.inner.len = start;
            let range_slice = core::slice::from_raw_parts(
                self.inner.ptr.as_ptr().add(start),
                end - start,
            );
            Drain {
                tail_start: end,
                tail_len: len - end,
                iter: range_slice.iter(),
                vec: NonNull::from(self),
            }
        }
    }

    /// Creates a splicing iterator that replaces the specified range in the
    /// vector with the given `replace_with` iterator and yields the removed
    /// items.
    #[inline]
    pub fn splice<R, I>(&mut self, range: R, replace_with: I) -> Splice<'_, I::IntoIter>
    where
        R: RangeBounds<usize>,
        I: IntoIterator<Item = T>,
    {
        // Adapted from Rust's `Vec::splice` function (MIT).
        // Copyright (c) The Rust Project Contributors
        // See NOTICE for full attribution.

        Splice {
            drain: self.drain(range),
            replace_with: replace_with.into_iter(),
        }
    }

    /// Forces the length of the vector to `new_len`.
    ///
    /// # Safety
    /// - `new_len` must be less than or equal to [`Self::capacity()`].
    /// - The elements at `old_len..new_len` must be initialized.
    pub(crate) unsafe fn set_len(&mut self, new_len: usize) {
        self.inner.len = new_len;
    }

    /// Returns a raw pointer to the vector's buffer, or a dangling raw pointer
    /// valid for zero sized reads if the vector didn't allocate.
    pub(crate) fn as_ptr(&self) -> *const T {
        self.inner.ptr.as_ptr()
    }

    /// Returns a raw mutable pointer to the vector's buffer, or a dangling
    /// raw pointer valid for zero sized reads if the vector didn't allocate.
    pub(crate) fn as_mut_ptr(&mut self) -> *mut T {
        self.inner.ptr.as_ptr()
    }

    /// Shortens the vector, keeping the first `target` elements and dropping
    /// the rest.
    pub fn truncate(&mut self, target: usize) {
        if target >= self.inner.len {
            return;
        }

        unsafe {
            // Safety:
            // - `target < len` because we checked this above.
            self.truncate_unchecked(target);
        }
    }

    /// # Safety
    ///
    /// May only be called if:
    /// - the reference count is `1`, and
    /// - `target < len` (i.e., this methods shrinks, it doesn't grow).
    pub(crate) unsafe fn truncate_unchecked(&mut self, target: usize) {
        let rest = self.inner.len - target;
        unsafe {
            // Safety:
            // - Since `target < len`, we maintain `len <= capacity`.
            self.inner.len = target;

            // Safety:
            // - The reference count is `1` as an invariant of this type.
            // - The pointer returned by `data_mut()` is valid for `capacity`
            //   writes.
            // - We have the invariant `len <= capacity`.
            // - Thus, `data_mut() + target` is valid for `len - target` writes.
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(
                self.inner.data_mut().add(target),
                rest,
            ));
        }
    }

    /// Grow the capacity to at least the `target` size.
    ///
    /// May only be called if:
    /// - `target > capacity` (i.e., this methods grows, it doesn't shrink).
    pub(crate) unsafe fn grow(&mut self, target: usize) {
        // Safety:
        // -
        unsafe { self.inner.grow(target) }
    }
}

impl<T> Drop for UniqueEcoVec<T> {
    fn drop(&mut self) {
        // Replace the default drop behavior for `EcoVec` to avoid an atomic
        // operation.

        unsafe {
            // Safety:
            // - We've already checked the reference count to ensure there are
            //   no other references.
            // - This is the last usage of the vector in the drop impl.
            // - It's undefined behavior to reference this after dropping.
            self.inner.drop_and_dealloc();
        }
    }
}

impl<T> Default for UniqueEcoVec<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Debug> Debug for UniqueEcoVec<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.as_slice().fmt(f)
    }
}

impl<T> Deref for UniqueEcoVec<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.inner.as_slice()
    }
}

impl<T> DerefMut for UniqueEcoVec<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.as_mut_slice()
    }
}

impl<T> FromIterator<T> for UniqueEcoVec<T> {
    fn from_iter<I>(iter: I) -> Self
    where
        I: IntoIterator<Item = T>,
    {
        let iter = iter.into_iter();
        let hint = iter.size_hint().0;
        let mut vec = Self::with_capacity(hint);

        for item in iter {
            vec.push(item);
        }

        vec
    }
}

impl<'a, T> IntoIterator for &'a UniqueEcoVec<T> {
    type IntoIter = core::slice::Iter<'a, T>;
    type Item = &'a T;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl<'a, T> IntoIterator for &'a mut UniqueEcoVec<T> {
    type IntoIter = core::slice::IterMut<'a, T>;
    type Item = &'a mut T;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_mut_slice().iter_mut()
    }
}

impl<T> IntoIterator for UniqueEcoVec<T> {
    type IntoIter = UniqueIntoIter<T>;
    type Item = T;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        UniqueIntoIter { front: 0, back: self.inner.len, vec: self }
    }
}

impl<T> Extend<T> for UniqueEcoVec<T> {
    fn extend<I>(&mut self, iter: I)
    where
        I: IntoIterator<Item = T>,
    {
        let iter = iter.into_iter();
        let hint = iter.size_hint().0;

        if hint > 0 {
            self.reserve(hint);
        }

        for value in iter {
            self.push(value);
        }
    }
}

impl<T: Clone> Clone for UniqueEcoVec<T> {
    /// Unlike [`EcoVec`], cloning copies all elements into a new allocation.
    fn clone(&self) -> Self {
        self.as_slice().into()
    }
}

/// An owned iterator over a [`UniqueEcoVec`].
pub struct UniqueIntoIter<T> {
    /// The underlying vector.
    vec: UniqueEcoVec<T>,
    /// How many elements we have already read from the front.
    /// If `unique` is true, these must not be dropped in our drop impl!
    ///
    /// Invariant: `0 <= front <= back`.
    front: usize,
    /// How many elements we have already read from the back.
    /// If `unique` is true, these must not be dropped in our drop impl!
    ///
    /// Invariant: `0 <= back <= len`.
    back: usize,
}

impl<T> UniqueIntoIter<T> {
    /// Returns the remaining items of this iterator as a slice.
    pub fn as_slice(&self) -> &[T] {
        unsafe {
            // Safety:
            // - The pointer returned by `data()` is valid for `len` reads.
            // - Since `front <= back <= len`, `data() + front` is valid for
            //   `back - front` reads.
            // - For more details, see `EcoVec::as_slice`.
            core::slice::from_raw_parts(
                self.vec.inner.data().add(self.front),
                self.back - self.front,
            )
        }
    }
}

impl<T> Iterator for UniqueIntoIter<T> {
    type Item = T;

    fn next(&mut self) -> Option<Self::Item> {
        (self.front < self.back).then(|| {
            let prev = self.front;
            self.front += 1;
            // Safety:
            // - We have unique ownership over the underlying allocation.
            // - The pointer returned by `data()` is valid for `len` reads.
            // - We know that `prev < self.back <= len`.
            // - We take ownership of the value and don't drop it again
            //   in our drop impl.
            unsafe { ptr::read(self.vec.inner.data().add(prev)) }
        })
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.len();
        (len, Some(len))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }
}

impl<T> ExactSizeIterator for UniqueIntoIter<T> {
    #[inline]
    fn len(&self) -> usize {
        self.back - self.front
    }
}

impl<T> Drop for UniqueIntoIter<T> {
    fn drop(&mut self) {
        if !self.vec.inner.is_allocated() {
            return;
        }

        // Safety:
        // We have unique ownership over the underlying allocation.
        unsafe {
            // Safety:
            // Set len to zero before dropping to prevent double dropping in
            // EcoVec's drop impl in case of panic.
            self.vec.inner.len = 0;

            // Safety:
            // - The elements in `..self.front` and `self.back..` have
            //   already been moved out of the vector. Thus, we only drop
            //   the elements that remain in the middle.
            // - For details about the slicing, see `Self::as_slice()`.
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(
                self.vec.inner.data_mut().add(self.front),
                self.back - self.front,
            ));
        }
    }
}

impl<T: Debug> Debug for UniqueIntoIter<T> {
    #[inline]
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.debug_tuple("IntoIter").field(&self.as_slice()).finish()
    }
}

impl<T> TryFrom<EcoVec<T>> for UniqueEcoVec<T> {
    type Error = EcoVec<T>;

    fn try_from(value: EcoVec<T>) -> Result<Self, Self::Error> {
        value.try_into_unique()
    }
}

impl<T> From<UniqueEcoVec<T>> for EcoVec<T> {
    fn from(value: UniqueEcoVec<T>) -> Self {
        value.share()
    }
}

impl<T: Clone> From<&[T]> for UniqueEcoVec<T> {
    fn from(value: &[T]) -> Self {
        let mut vec = Self::new();
        vec.extend_from_slice(value);
        vec
    }
}

impl<T, const N: usize> From<[T; N]> for UniqueEcoVec<T> {
    fn from(value: [T; N]) -> Self {
        let mut vec = Self::new();
        unsafe {
            // Safety: Array's IntoIter implements `TrustedLen`.
            vec.extend_from_trusted(value);
        }
        vec
    }
}

impl<T> From<Vec<T>> for UniqueEcoVec<T> {
    fn from(value: Vec<T>) -> Self {
        // Safety:
        // `inner` must be unique because it was just created.
        unsafe { EcoVec::from(value).into_unique_unchecked() }
    }
}

impl<T: PartialEq> PartialEq<[T]> for UniqueEcoVec<T> {
    fn eq(&self, other: &[T]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq> PartialEq<UniqueEcoVec<T>> for [T] {
    fn eq(&self, other: &UniqueEcoVec<T>) -> bool {
        self == other.as_slice()
    }
}

impl<T: Hash> Hash for UniqueEcoVec<T> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}
