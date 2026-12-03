-- | A binary min-heap living in an `STArray`.
-- |
-- | The smallest element according to the heap's ordering is always on top.
-- | For a max-heap, flip the ordering: `newBy (flip compare)`.
module Yoga.ST.Heap
  ( STHeap
  , newOrd
  , newBy
  , newWithCapacity
  , newWithCapacityBy
  , fromArray
  , fromArrayBy
  , push
  , pop
  , peek
  , size
  , isEmpty
  , drain
  , toArray
  , toSortedArray
  , whileJust
  ) where

import Prelude

import Control.Monad.Rec.Class (class MonadRec, Step(..), tailRecM)
import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Array.ST.Partial as Unchecked
import Data.Int.Bits (shr)
import Data.Maybe (Maybe(..))
import Partial.Unsafe (unsafePartial)

-- | A mutable binary heap whose elements are ordered by the comparison it was
-- | created with.
newtype STHeap r a = STHeap
  { elements :: STArray r a
  , order :: a -> a -> Ordering
  }

-- | An empty heap ordered by the element type's `Ord` instance.
newOrd :: forall @a r. Ord a => ST r (STHeap r a)
newOrd = newBy compare

-- | An empty heap ordered by the given comparison.
newBy :: forall @a r. (a -> a -> Ordering) -> ST r (STHeap r a)
newBy order = do
  elements <- STArray.new
  pure (STHeap { elements, order })

-- | An empty heap expecting about `capacity` elements.
-- |
-- | An `STArray` cannot reserve room without elements to fill it, so the
-- | capacity is only a hint; the heap grows as needed either way.
newWithCapacity :: forall @a r. Ord a => Int -> ST r (STHeap r a)
newWithCapacity = newWithCapacityBy compare

-- | `newWithCapacity` with an explicit comparison.
newWithCapacityBy :: forall @a r. (a -> a -> Ordering) -> Int -> ST r (STHeap r a)
newWithCapacityBy order _capacityHint = newBy order

-- | A heap holding the elements of an array, built in linear time.
fromArray :: forall r a. Ord a => Array a -> ST r (STHeap r a)
fromArray = fromArrayBy compare

-- | `fromArray` with an explicit comparison.
fromArrayBy :: forall r a. (a -> a -> Ordering) -> Array a -> ST r (STHeap r a)
fromArrayBy order array = do
  elements <- STArray.thaw array
  count <- STArray.length elements
  ST.for 0 (count `shr` 1) \offset -> do
    let parentIndex = (count `shr` 1) - 1 - offset
    parent <- readAt elements parentIndex
    siftDown order elements count parentIndex parent
  pure (STHeap { elements, order })

-- | Adds an element.
push :: forall r a. a -> STHeap r a -> ST r Unit
push element (STHeap heap) = do
  count <- STArray.push element heap.elements
  siftUp heap.order heap.elements (count - 1) element

-- | Removes and returns the smallest element.
pop :: forall r a. STHeap r a -> ST r (Maybe a)
pop (STHeap heap) = do
  removedLast <- STArray.pop heap.elements
  remaining <- STArray.length heap.elements
  case removedLast of
    Just last | remaining > 0 -> Just <$> replaceTopWith remaining last
    _ -> pure removedLast
  where
  replaceTopWith remaining last = do
    top <- readAt heap.elements 0
    siftDown heap.order heap.elements remaining 0 last
    pure top

-- | The smallest element, left in place.
peek :: forall r a. STHeap r a -> ST r (Maybe a)
peek (STHeap heap) = STArray.peek 0 heap.elements

-- | The number of elements.
size :: forall r a. STHeap r a -> ST r Int
size (STHeap heap) = STArray.length heap.elements

isEmpty :: forall r a. STHeap r a -> ST r Boolean
isEmpty heap = (_ == 0) <$> size heap

-- | Removes every element, returning them smallest first.
drain :: forall r a. STHeap r a -> ST r (Array a)
drain heap = do
  sorted <- STArray.new
  count <- size heap
  ST.for 0 count \_ -> do
    smallest <- pop heap
    case smallest of
      Just element -> void (STArray.push element sorted)
      Nothing -> pure unit
  STArray.unsafeFreeze sorted

-- | Every element in no particular order, leaving the heap untouched.
toArray :: forall r a. STHeap r a -> ST r (Array a)
toArray (STHeap heap) = STArray.freeze heap.elements

-- | Every element smallest first, leaving the heap untouched.
toSortedArray :: forall r a. STHeap r a -> ST r (Array a)
toSortedArray (STHeap heap) = do
  copy <- STArray.clone heap.elements
  drain (STHeap heap { elements = copy })

-- | Runs `body` on everything `next` produces, until it produces `Nothing`.
-- |
-- | ```purescript
-- | whileJust (Heap.pop closestFirst) \node -> ...
-- | ```
whileJust :: forall m a. MonadRec m => m (Maybe a) -> (a -> m Unit) -> m Unit
whileJust next body = tailRecM step unit
  where
  step _ = next >>= case _ of
    Just value -> Loop unit <$ body value
    Nothing -> pure (Done unit)

-- | Moves `element`, conceptually sitting at `startIndex`, towards the root
-- | until its parent is no greater, shifting the parents it passes down.
siftUp :: forall r a. (a -> a -> Ordering) -> STArray r a -> Int -> a -> ST r Unit
siftUp order elements startIndex element = moveUp startIndex
  where
  moveUp index =
    if index == 0 then writeAt elements 0 element
    else do
      let parentIndex = (index - 1) `shr` 1
      parent <- readAt elements parentIndex
      case order element parent of
        LT -> do
          writeAt elements index parent
          moveUp parentIndex
        _ -> writeAt elements index element

-- | Moves `element`, conceptually sitting at `startIndex`, towards the leaves
-- | until no child is smaller, shifting the children it passes up.
siftDown :: forall r a. (a -> a -> Ordering) -> STArray r a -> Int -> Int -> a -> ST r Unit
siftDown order elements count startIndex element = moveDown startIndex
  where
  moveDown index = do
    let leftIndex = index + index + 1
    if leftIndex >= count then writeAt elements index element
    else do
      childIndex <- smallerChildIndex leftIndex
      child <- readAt elements childIndex
      case order child element of
        LT -> do
          writeAt elements index child
          moveDown childIndex
        _ -> writeAt elements index element

  smallerChildIndex leftIndex = do
    let rightIndex = leftIndex + 1
    if rightIndex >= count then pure leftIndex
    else do
      left <- readAt elements leftIndex
      right <- readAt elements rightIndex
      pure case order right left of
        LT -> rightIndex
        _ -> leftIndex

-- | Reads an index the caller knows to be in bounds.
readAt :: forall r a. STArray r a -> Int -> ST r a
readAt elements index = unsafePartial (Unchecked.peek index elements)

-- | Writes an index the caller knows to be in bounds.
writeAt :: forall r a. STArray r a -> Int -> a -> ST r Unit
writeAt elements index element = unsafePartial (Unchecked.poke index element elements)
