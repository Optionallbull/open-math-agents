import Lean

set_option autoImplicit false

namespace A166944

theorem even_offset (n b : Nat) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    n.gcd (n - 1 + b) = n.gcd (b - 1) := by
  have h : n - 1 + b = (b - 1) + n := by omega
  rw [h]
  simpa using Nat.gcd_add_mul_right_right n (b - 1) 1

theorem odd_offset (n b : Nat) (hn : 2 ≤ n) :
    (n - 2).gcd (n - 1 + b) = (n - 2).gcd (b + 1) := by
  have h : n - 1 + b = (b + 1) + (n - 2) := by omega
  rw [h]
  simpa using Nat.gcd_add_mul_right_right (n - 2) (b + 1) 1

theorem unit_preserves_offset (n b : Nat) (hn : 1 ≤ n) :
    n - 1 + b + 1 - n = b := by
  omega

def recordsFrom : Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _, _ => []
  | fuel + 1, n, previous, record =>
    let delta := (if n % 2 = 0 then n else n - 2).gcd previous
    if record < delta then
      (n, delta) :: recordsFrom fuel (n + 1) (previous + delta) delta
    else
      recordsFrom fuel (n + 1) (previous + delta) record

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem direct_records_through_1000 :
    recordsFrom 999 2 2 1 =
      [(2, 2), (5, 3), (9, 7), (15, 13), (45, 43), (141, 139), (315, 313), (663, 661)] := by
  decide +kernel

end A166944
