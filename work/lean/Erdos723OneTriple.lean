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

end Erdos723OneTriple
