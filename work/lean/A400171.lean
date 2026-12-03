import Lean

set_option autoImplicit false

namespace A400171

theorem prefix_residue (p earlier weight exponent tail : Nat) :
    (earlier + exponent * weight + p * tail) % p =
      (earlier + exponent * weight) % p := by
  rw [Nat.add_mod (earlier + exponent * weight) (p * tail) p]
  simp

theorem derivative_residue (p exponent cofactor tail : Nat) :
    (exponent * cofactor + p * tail) % p =
      (exponent * cofactor) % p := by
  have h := prefix_residue p 0 cofactor exponent tail
  rwa [Nat.zero_add] at h

theorem three_cannot_repeat (earlier tail quotient : Nat) (he : earlier ≤ 1) :
    earlier + 4 + 3 * tail ≠ 3 * quotient := by
  omega

theorem five_repeated_exponents (s2 s3 exponent tail quotient : Nat)
    (h2 : s2 ≤ 1) (h3 : s3 ≤ 1) (he : 2 ≤ exponent) (hp : exponent < 5)
    (h : s2 + 2 * s3 + 6 * exponent + 5 * tail = 5 * quotient) :
    (exponent = 2 ∧ s2 = 1 ∧ s3 = 1) ∨
      (exponent = 3 ∧ s2 = 0 ∧ s3 = 1) ∨
      (exponent = 4 ∧ s2 = 1 ∧ s3 = 0) := by
  have hmod : (s2 + 2 * s3 + 6 * exponent) % 5 = 0 := by
    have hprefix := prefix_residue 5 (s2 + 2 * s3) 6 exponent tail
    rw [Nat.mul_comm exponent 6, h] at hprefix
    simpa using hprefix.symm
  have hs2 : s2 = 0 ∨ s2 = 1 := by omega
  have hs3 : s3 = 0 ∨ s3 = 1 := by omega
  have hexp : exponent = 2 ∨ exponent = 3 ∨ exponent = 4 := by omega
  rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
    rcases hexp with rfl | rfl | rfl <;> simp_all

end A400171
