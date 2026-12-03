import Std

namespace Erdos723OneTriple

/- This file kernel-checks only the finite ten-point subcase, not Erdos 723 itself. -/

/-- Number of selected points among the ten labels `0, ..., 9`. -/
def pointCount (mask : Nat) : Nat :=
  (List.range 10).countP fun i => mask.testBit i

/-- All ten-point masks of a prescribed size. -/
def masksOfSize (k : Nat) : List Nat :=
  (List.range 1024).filter fun mask => pointCount mask == k

/-- The unique forbidden collinear triple is represented by labels `0, 1, 2`. -/
def isArc (mask : Nat) : Bool :=
  !(mask.testBit 0 && mask.testBit 1 && mask.testBit 2)

def arcMasks (k : Nat) : List Nat :=
  (masksOfSize k).filter isArc

def isSubset (small big : Nat) : Bool :=
  (List.range 10).all fun i => !small.testBit i || big.testBit i

/-- Number of nine-arcs inside the ten-set that extend an eight-arc. -/
def internalExtensions (eightArc : Nat) : Nat :=
  (arcMasks 9).countP fun nineArc => isSubset eightArc nineArc

def extensionMultiplicity (e : Nat) : Nat :=
  (arcMasks 8).countP fun eightArc => internalExtensions eightArc == e

/-- The unordered pairs of distinct nine-arcs, represented in increasing mask order. -/
def nineArcPairs : List (Nat × Nat) :=
  (arcMasks 9).flatMap fun first =>
    (arcMasks 9).filterMap fun second =>
      if first < second then some (first, second) else none

/-- The eight-arcs contained in both members of a pair of nine-arcs. -/
def commonEightArcs (pair : Nat × Nat) : List Nat :=
  (arcMasks 8).filter fun eightArc =>
    isSubset eightArc pair.1 && isSubset eightArc pair.2

def intersectionPointCount (pair : Nat × Nat) : Nat :=
  (List.range 10).countP fun i =>
    pair.1.testBit i && pair.2.testBit i

def unionPointCount (pair : Nat × Nat) : Nat :=
  (List.range 10).countP fun i =>
    pair.1.testBit i || pair.2.testBit i

set_option maxRecDepth 100000 in
theorem nineArcCount : (arcMasks 9).length = 3 := by decide

set_option maxRecDepth 100000 in
theorem eightArcCount : (arcMasks 8).length = 24 := by decide

set_option maxRecDepth 100000 in
theorem oneExtensionCount : extensionMultiplicity 1 = 21 := by decide

set_option maxRecDepth 100000 in
theorem twoExtensionCount : extensionMultiplicity 2 = 3 := by decide

set_option maxRecDepth 100000 in
theorem extensionIncidenceCount :
    (arcMasks 8).foldl (fun total eightArc => total + internalExtensions eightArc) 0 = 27 := by
  decide

set_option maxRecDepth 100000 in
theorem nineArcPairCount : nineArcPairs.length = 3 := by decide

set_option maxRecDepth 100000 in
theorem nineArcPairsHaveUniqueCommonEightArc :
    nineArcPairs.all (fun pair => (commonEightArcs pair).length == 1) = true := by
  decide

set_option maxRecDepth 100000 in
theorem nineArcPairIntersectionsHaveEightPoints :
    nineArcPairs.all (fun pair => intersectionPointCount pair == 8) = true := by
  decide

set_option maxRecDepth 100000 in
theorem nineArcPairUnionsCoverTenPoints :
    nineArcPairs.all (fun pair => unionPointCount pair == 10) = true := by
  decide

end Erdos723OneTriple
