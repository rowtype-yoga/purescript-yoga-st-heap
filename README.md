# purescript-yoga-st-heap

A mutable binary min-heap for the `ST` monad. Pure PureScript on top of `STArray`, no FFI, so it runs
on every backend.

```purescript
shortestDistances :: Graph -> Int -> Array (Maybe Int)
shortestDistances graph source = STArray.run do
  distances <- STArray.thaw (Array.replicate (Array.length graph) Nothing)
  closestFirst <- Heap.fromArray [ 0 /\ source ]
  whileJust (Heap.pop closestFirst) \(distance /\ node) -> do
    unsettled <- isUnsettled node distances
    when unsettled do
      _ <- distances # STArray.poke node (Just distance)
      for_ (edgesFrom node) \edge -> closestFirst # Heap.push ((distance + edge.weight) /\ edge.to)
  pure distances
  where
  edgesFrom node = fold (Array.index graph node)

  isUnsettled :: forall r. Int -> STArray r (Maybe Int) -> ST r Boolean
  isUnsettled node distances = (isNothing <<< join) <$> STArray.peek node distances
```

That's Dijkstra. The heap always comes last, so it reads `closestFirst # Heap.push x`.

## What's in it

| | |
| --- | --- |
| `newOrd`, `newBy compare` | an empty heap, ordered by `Ord` or by a comparison you hand it |
| `newWithCapacity`, `newWithCapacityBy` | same, with a size hint |
| `fromArray`, `fromArrayBy` | build from an array in linear time |
| `push`, `pop`, `peek` | add, take out the smallest, look at the smallest |
| `size`, `isEmpty` | |
| `drain` | take everything out, smallest first |
| `toSortedArray`, `toArray` | everything smallest first or in any order, heap stays as it is |
| `whileJust` | loop until something returns `Nothing`, e.g. `whileJust (Heap.pop heap) \x -> ...` |

Want a max-heap? Flip the ordering: `Heap.newBy (flip compare)`.

In `Effect`, wrap the calls in `liftST`.

## Installing

```yaml
package:
  dependencies:
    - yoga-st-heap
```
