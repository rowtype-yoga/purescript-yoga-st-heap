module Test.Main where

import Prelude

import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Data.Array as Array
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Foldable (fold, for_)
import Data.Maybe (Maybe(..), isNothing)
import Data.Tuple.Nested (type (/\), (/\))
import Effect (Effect)
import Test.Spec (describe, it)
import Test.Spec.Assertions (shouldEqual)
import Test.Spec.Reporter (consoleReporter)
import Test.Spec.Runner.Node (runSpecAndExitProcess)
import Yoga.ST.Heap (STHeap, whileJust)
import Yoga.ST.Heap as Heap

main :: Effect Unit
main = runSpecAndExitProcess [ consoleReporter ] do
  describe "Yoga.ST.Heap" do
    it "drains what it was built from in sorted order" do
      for_ manyInputs \input ->
        ST.run (Heap.fromArray input >>= Heap.drain) `shouldEqual` Array.sort input

    it "drains what was pushed in sorted order" do
      for_ manyInputs \input ->
        ST.run (pushedOneByOne input >>= Heap.drain) `shouldEqual` Array.sort input

    it "is a max-heap with a flipped ordering" do
      for_ manyInputs \input ->
        ST.run (Heap.fromArrayBy (flip compare) input >>= Heap.drain) `shouldEqual` Array.reverse (Array.sort input)

    it "pops what a sorted reference array would under interleaved pushes and pops" do
      for_ manySeeds \seed -> do
        let operations = randomInts seed 400
        ST.run (heapPops operations) `shouldEqual` referencePops operations

    it "returns Nothing when popping or peeking an empty heap" do
      ST.run (Heap.newOrd @Int >>= Heap.pop) `shouldEqual` Nothing
      ST.run (Heap.newOrd @Int >>= Heap.peek) `shouldEqual` Nothing

    it "peeks the smallest element without removing it" do
      ST.run topAndSizeAfterPeeking `shouldEqual` (Just 3 /\ 3)

    it "tracks its size and emptiness" do
      ST.run sizesWhilePushingAndPopping `shouldEqual` [ 0, 1, 2, 1, 0 ]
      ST.run (Heap.newWithCapacity @Int 100 >>= Heap.isEmpty) `shouldEqual` true
      ST.run (Heap.fromArray [ 1 ] >>= Heap.isEmpty) `shouldEqual` false

    it "finds shortest paths with Dijkstra's algorithm" do
      shortestDistances exampleGraph 0 `shouldEqual` [ Just 0, Just 3, Just 1, Just 4, Nothing ]

    it "loops over everything it pops with whileJust" do
      ST.run (poppedWithWhileJust [ 4, 1, 3, 1 ]) `shouldEqual` [ 1, 1, 3, 4 ]

    it "lists its elements in sorted order without consuming them" do
      ST.run sortedTwice `shouldEqual` ([ 1, 2, 3 ] /\ [ 1, 2, 3 ])

    it "lists its elements in some order without consuming them" do
      Array.sort (ST.run (Heap.fromArray [ 3, 1, 2 ] >>= Heap.toArray)) `shouldEqual` [ 1, 2, 3 ]
  where
  manySeeds = Array.range 1 200
  manyInputs = manySeeds <#> \seed -> randomInts seed (seed * 7 `mod` 300) <#> (_ `mod` 50)

  pushedOneByOne :: forall r. Array Int -> ST r (STHeap r Int)
  pushedOneByOne input = do
    heap <- Heap.newOrd
    for_ input \element -> Heap.push element heap
    pure heap

  sizesWhilePushingAndPopping :: forall r. ST r (Array Int)
  sizesWhilePushingAndPopping = do
    heap <- Heap.newOrd
    empty <- Heap.size heap
    Heap.push 2 heap
    one <- Heap.size heap
    Heap.push 1 heap
    two <- Heap.size heap
    _ <- Heap.pop heap
    oneAgain <- Heap.size heap
    _ <- Heap.pop heap
    emptyAgain <- Heap.size heap
    pure [ empty, one, two, oneAgain, emptyAgain ]

  topAndSizeAfterPeeking :: forall r. ST r (Maybe Int /\ Int)
  topAndSizeAfterPeeking = do
    heap <- Heap.fromArray [ 5, 3, 9 ]
    top <- Heap.peek heap
    count <- Heap.size heap
    pure (top /\ count)

  sortedTwice :: forall r. ST r (Array Int /\ Array Int)
  sortedTwice = do
    heap <- Heap.fromArray [ 3, 1, 2 ]
    first <- Heap.toSortedArray heap
    second <- Heap.drain heap
    pure (first /\ second)

  heapPops :: forall r. Array Int -> ST r (Array (Maybe Int))
  heapPops operations = do
    heap <- Heap.newOrd
    popped <- STArray.new
    for_ operations \operation ->
      if isPush operation then Heap.push (operation / 2) heap
      else Heap.pop heap >>= \result -> void (STArray.push result popped)
    STArray.unsafeFreeze popped

  referencePops :: Array Int -> Array (Maybe Int)
  referencePops operations = Array.foldl step ([] /\ []) operations # \(_ /\ popped) -> popped
    where
    step (sorted /\ popped) operation =
      if isPush operation then Array.insert (operation / 2) sorted /\ popped
      else Array.drop 1 sorted /\ Array.snoc popped (Array.head sorted)

  isPush operation = operation `mod` 2 == 0

randomInts :: Int -> Int -> Array Int
randomInts seed count = Array.drop 1 (Array.scanl (\previous _ -> nextRandom previous) seed (Array.replicate count unit))
  where
  nextRandom previous = (previous * 48271) `mod` 2147483647

type Graph = Array (Array Edge)

type Edge = { to :: Int, weight :: Int }

exampleGraph :: Graph
exampleGraph =
  [ [ { to: 1, weight: 4 }, { to: 2, weight: 1 } ]
  , [ { to: 3, weight: 1 } ]
  , [ { to: 1, weight: 2 }, { to: 3, weight: 5 } ]
  , []
  , [ { to: 0, weight: 1 } ]
  ]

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

poppedWithWhileJust :: forall r. Array Int -> ST r (Array Int)
poppedWithWhileJust input = do
  heap <- Heap.fromArray input
  popped <- STArray.new
  whileJust (Heap.pop heap) \smallest -> void (popped # STArray.push smallest)
  STArray.unsafeFreeze popped
