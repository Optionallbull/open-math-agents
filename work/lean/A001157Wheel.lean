import Lean

set_option autoImplicit false

namespace A001157

def wheelOffsets (modulus residue : Nat) : List Nat :=
  ((List.range modulus).map (fun n => n + 1)).filter
    (fun offset => Nat.gcd (residue + offset) modulus == 1)

def wheelSlackNumerator (modulus residue : Nat) : Nat :=
  let offsets := wheelOffsets modulus residue
  let count := offsets.length
  (offsets.zip (List.range count)).foldl
    (fun peak entry => max peak (modulus * (2 * entry.2 + 1) - 2 * count * entry.1)) 0

def wheelRows (modulus : Nat) : List (Nat × Nat) :=
  ((List.range modulus).filter (fun residue => Nat.gcd residue modulus == 1)).map
    (fun residue => (residue, wheelSlackNumerator modulus residue))

theorem wheel_two : wheelRows 2 = [(1, 0)] := by decide +kernel

theorem wheel_six : wheelRows 6 = [(1, 0), (5, 0)] := by decide +kernel

theorem wheel_thirty :
    wheelRows 30 = [(1, 0), (7, 18), (11, 22), (13, 0),
      (17, 0), (19, 0), (23, 0), (29, 10)] := by
  decide +kernel

end A001157
