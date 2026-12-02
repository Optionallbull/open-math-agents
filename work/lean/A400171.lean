import Lean

set_option autoImplicit false

namespace A400171

theorem prefix_residue (p prefix weight exponent tail : Nat) :
    (prefix + exponent * weight + p * tail) % p =
      (prefix + exponent * weight) % p := by
  rw [Nat.add_mod (prefix + exponent * weight) (p * tail) p]
  simp

theorem derivative_residue (p exponent cofactor tail : Nat) :
    (exponent * cofactor + p * tail) % p =
      (exponent * cofactor) % p := by
  simpa using prefix_residue p 0 cofactor exponent tail

theorem three_cannot_repeat (earlier tail quotient : Nat) (he : earlier ≤ 1) :
    earlier + 4 + 3 * tail ≠ 3 * quotient := by
  omega

theorem five_repeated_exponents (s2 s3 exponent tail quotient : Nat)
    (h2 : s2 ≤ 1) (h3 : s3 ≤ 1) (he : 2 ≤ exponent) (hp : exponent < 5)
    (h : s2 + 2 * s3 + 6 * exponent + 5 * tail = 5 * quotient) :
    (exponent = 2 ∧ s2 = 1 ∧ s3 = 1) ∨
      (exponent = 3 ∧ s2 = 0 ∧ s3 = 1) ∨
      (exponent = 4 ∧ s2 = 1 ∧ s3 = 0) := by
  omega

end A400171
