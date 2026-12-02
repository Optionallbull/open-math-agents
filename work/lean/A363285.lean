import Lean

set_option autoImplicit false

namespace A363285

theorem prime_part_identity (s p : Int) :
    (s - 1) * (p + 1) - s * p = s - p - 1 := by
  grind

theorem small_factor_exceeds_half (s p cofactor : Int)
    (_hs : 8 ≤ s) (hp : 3 ≤ p) (hsmall : p ≤ s - 3)
    (hcofactor : p ≤ cofactor) :
    s < 2 * ((s - 1 - p) * cofactor) := by
  have hfirst : 0 ≤ (p - 2) * (s - 3 - p) :=
    Int.mul_nonneg (by omega) (by omega)
  have hfirstEq :
      (p - 2) * (s - 3 - p) = (s - 1 - p) * p - 2 * (s - 3) := by
    grind
  rw [hfirstEq] at hfirst
  have hsecond : 0 ≤ (s - 1 - p) * (cofactor - p) :=
    Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_sub] at hsecond
  omega

def traceOnes (modulus : Nat) : Nat → Nat → Nat → Nat
  | 0, u, _ => u
  | fuel + 1, u, v =>
    traceOnes modulus fuel ((u * v + modulus - 4) % modulus)
      ((v * v + modulus - 2) % modulus)

def traceDouble (modulus : Nat) : Nat → Nat → Nat
  | 0, u => u
  | fuel + 1, u => traceDouble modulus fuel ((u * u + modulus - 2) % modulus)

def p741 : Nat := (2 ^ 789 - 1) * 2 ^ 741 - 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Lucas trace residue for the certificate at index 741. -/
theorem trace_certificate_741 :
    traceDouble p741 740 (traceOnes p741 789 2 4) = p741 - 2 := by
  decide +kernel

end A363285
