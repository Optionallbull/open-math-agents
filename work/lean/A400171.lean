import Lean

set_option autoImplicit false

namespace A400171

theorem prefix_residue (p earlier weight exponent tail : Nat) :
    (earlier + exponent * weight + p * tail) % p =
      (earlier + exponent * weight) % p := by
  rw [Nat.add_mod (earlier + exponent * weight) (p * tail) p]
  simp


/-- Once the contribution of smaller primes is fixed, a weight coprime to the
modulus permits at most one exponent below that modulus whose prefix vanishes. -/
theorem prefix_exponent_unique
    (p earlier weight e f : Nat)
    (hcoprime : Nat.gcd p weight = 1)
    (he : (earlier + e * weight) % p = 0)
    (hf : (earlier + f * weight) % p = 0)
    (helt : e < p) (hflt : f < p) : e = f := by
  have hsum :
      Nat.ModEq p (earlier + e * weight) (earlier + f * weight) := by
    change (earlier + e * weight) % p = (earlier + f * weight) % p
    rw [he, hf]
  have hmul : Nat.ModEq p (e * weight) (f * weight) :=
    Nat.ModEq.add_left_cancel' earlier hsum
  have hef : Nat.ModEq p e f :=
    Nat.ModEq.cancel_right_of_coprime hcoprime hmul
  change e % p = f % p at hef
  rwa [Nat.mod_eq_of_lt helt, Nat.mod_eq_of_lt hflt] at hef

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
  have hmod : (s2 + 2 * s3 + 6 * exponent) % 5 = 0 := by
    have hprefix := prefix_residue 5 (s2 + 2 * s3) 6 exponent tail
    rw [Nat.mul_comm exponent 6, h] at hprefix
    simpa using hprefix.symm
  have hs2 : s2 = 0 ∨ s2 = 1 := by omega
  have hs3 : s3 = 0 ∨ s3 = 1 := by omega
  have hexp : exponent = 2 ∨ exponent = 3 ∨ exponent = 4 := by omega
  rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
    rcases hexp with rfl | rfl | rfl <;> simp_all


/-- In an equality case, if 7 is repeated, the prefix congruences at 3, 5,
and 7 leave exactly nine possible exponent patterns below and at 7.
The tuple order in each case is (v₇, v₂, v₃, v₅). -/
theorem seven_repeated_exponents
    (e2 e3 e5 e7 tail quotient : Nat)
    (h2 : e2 ≤ 1) (h3 : e3 ≤ 1) (h5bound : e5 < 5)
    (h7lo : 2 ≤ e7) (h7hi : e7 < 7)
    (h5 : 2 ≤ e5 →
      (e5 = 2 ∧ e2 = 1 ∧ e3 = 1) ∨
      (e5 = 3 ∧ e2 = 0 ∧ e3 = 1) ∨
      (e5 = 4 ∧ e2 = 1 ∧ e3 = 0))
    (h : e2 + 2 * e3 + 6 * e5 + 30 * e7 + 7 * tail = 7 * quotient) :
    (e7 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 0) ∨
    (e7 = 3 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 1) ∨
    (e7 = 3 ∧ e2 = 1 ∧ e3 = 0 ∧ e5 = 0) ∨
    (e7 = 3 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 2) ∨
    (e7 = 4 ∧ e2 = 0 ∧ e3 = 0 ∧ e5 = 1) ∨
    (e7 = 4 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 3) ∨
    (e7 = 5 ∧ e2 = 1 ∧ e3 = 0 ∧ e5 = 4) ∨
    (e7 = 6 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 0) ∨
    (e7 = 6 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 1) := by
  have hmod : (e2 + 2 * e3 + 6 * e5 + 30 * e7) % 7 = 0 := by
    have hprefix :=
      prefix_residue 7 (e2 + 2 * e3 + 6 * e5) 30 e7 tail
    rw [Nat.mul_comm e7 30, h] at hprefix
    simpa using hprefix.symm
  have he2 : e2 = 0 ∨ e2 = 1 := by omega
  have he3 : e3 = 0 ∨ e3 = 1 := by omega
  have he5 : e5 = 0 ∨ e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 := by omega
  have he7 : e7 = 2 ∨ e7 = 3 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 := by omega
  rcases he2 with rfl | rfl <;>
    rcases he3 with rfl | rfl <;>
    rcases he5 with rfl | rfl | rfl | rfl | rfl <;>
    rcases he7 with rfl | rfl | rfl | rfl | rfl <;>
    simp_all

end A400171
