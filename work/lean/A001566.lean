import Lean

set_option autoImplicit false

namespace A001566

def term : Nat → Int
  | 0 => 3
  | n + 1 => term n ^ 2 - 2

/-- The OEIS comment writes 8a + 7, while its displayed values use 40a + 7. -/
def normalized (divisor : Int) (n : Nat) : Int := (term n - 7) / divisor

private theorem step_mod (m x y : Int) (h : x % m = y % m) :
    (x ^ 2 - 2) % m = (y ^ 2 - 2) % m := by
  have hs : x ^ 2 % m = y ^ 2 % m := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.mul_emod x x, Int.mul_emod y y, h]
  simpa only [Int.emod_sub_emod] using congrArg (fun r => (r - 2) % m) hs

private theorem shift_mod (m : Int) (a b : Nat) (h : term a % m = term b % m)
    (k : Nat) : term (a + k) % m = term (b + k) % m := by
  induction k with
  | zero => exact h
  | succ k ih => exact step_mod m _ _ ih

private theorem residue_seven (k : Nat) : term (1 + 9 * k) % 14440 = 7 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h10 : term 10 % 14440 = term 1 % 14440 := by decide +kernel
    have h := shift_mod 14440 10 1 h10 (9 * k)
    rw [show 1 + 9 * (k + 1) = 10 + 9 * k by omega, h, ih]

/-- A positive-index counterexample for both normalizations of the OEIS comment. -/
theorem counterexample_at_ten :
    0 < normalized 40 10 ∧ (19 : Int) ^ 2 ∣ normalized 40 10 := by
  decide +kernel

theorem counterexample_at_ten_div_eight :
    0 < normalized 8 10 ∧ (19 : Int) ^ 2 ∣ normalized 8 10 := by
  decide +kernel

/-- The same square divides the normalized term at every index 10, 19, 28, and so on. -/
theorem square_divides_progression (k : Nat) :
    (19 : Int) ^ 2 ∣ normalized 40 (10 + 9 * k) := by
  have h := residue_seven (k + 1)
  rw [show 1 + 9 * (k + 1) = 10 + 9 * k by omega] at h
  have hd := Int.emod_add_mul_ediv (term (10 + 9 * k)) 14440
  rw [h] at hd
  refine ⟨term (10 + 9 * k) / 14440, ?_⟩
  unfold normalized
  omega

theorem alternate_divisibility (k : Nat) : (55 : Int) ∣ normalized 40 (1 + 2 * k) := by
  have h : term (1 + 2 * k) % 2200 = 7 := by
    induction k with
    | zero => decide
    | succ k ih =>
      have h3 : term 3 % 2200 = term 1 % 2200 := by decide
      have hs := shift_mod 2200 3 1 h3 (2 * k)
      rw [show 1 + 2 * (k + 1) = 3 + 2 * k by omega, hs, ih]
  have hd := Int.emod_add_mul_ediv (term (1 + 2 * k)) 2200
  rw [h] at hd
  refine ⟨term (1 + 2 * k) / 2200, ?_⟩
  unfold normalized
  omega

def companion : Nat → Int
  | 0 => 1
  | n + 1 => term n * companion n

private theorem pell (n : Nat) : term n ^ 2 - 5 * companion n ^ 2 = 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [term, companion, Int.pow_succ, Int.pow_zero, Int.one_mul] at *
    grind

private theorem term_mod_forty (k : Nat) : term (k + 1) % 40 = 7 := by
  induction k with
  | zero => decide
  | succ k ih => exact (step_mod 40 (term (k + 1)) 7 ih).trans (by decide)

private theorem companion_odd (n : Nat) : companion n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : term n % 2 = 1 := by
      cases n with
      | zero => decide
      | succ n =>
        have h := term_mod_forty n
        omega
    rw [companion, Int.mul_emod, h, ih]
    decide

private theorem term_lower (n : Nat) : 3 ≤ term n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := Int.mul_le_mul_of_nonneg_right ih (by omega : 0 ≤ term n)
    simp only [term, Int.pow_succ, Int.pow_zero, Int.one_mul]
    omega

private theorem companion_positive (n : Nat) : 0 < companion n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := term_lower n
    exact Int.mul_pos (by omega : 0 < term n) ih

/-- The two square discriminants for the triangular and heptagonal formulas. -/
theorem polygonal_discriminants (n : Nat) :
    8 * normalized 40 (n + 2) + 1 = companion (n + 1) ^ 2 ∧
    40 * normalized 40 (n + 2) + 9 = term (n + 1) ^ 2 := by
  have hd := Int.emod_add_mul_ediv (term (n + 2)) 40
  rw [term_mod_forty (n + 1)] at hd
  have hp := pell (n + 1)
  have he : term (n + 2) = term (n + 1) ^ 2 - 2 := rfl
  unfold normalized
  omega

/-- The normalization matching the listed values is triangular and heptagonal. -/
theorem triangular_and_heptagonal (n : Nat) :
    ∃ t h : Int, 0 ≤ t ∧ 0 < h ∧
      2 * normalized 40 (n + 2) = t * (t + 1) ∧
      2 * normalized 40 (n + 2) = h * (5 * h - 3) := by
  obtain ⟨ht, hh⟩ := polygonal_discriminants n
  let t := (companion (n + 1) - 1) / 2
  let h := (term (n + 1) + 3) / 10
  have hOdd := companion_odd (n + 1)
  have hMod := term_mod_forty n
  have hT : companion (n + 1) = 2 * t + 1 := by dsimp [t]; omega
  have hH : term (n + 1) = 10 * h - 3 := by dsimp [h]; omega
  have hPosT := companion_positive (n + 1)
  have hPosH := term_lower (n + 1)
  refine ⟨t, h, by omega, by omega, ?_, ?_⟩
  · rw [hT] at ht
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at ht
    grind
  · rw [hH] at hh
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at hh
    grind

#print axioms counterexample_at_ten
#print axioms counterexample_at_ten_div_eight
#print axioms square_divides_progression
#print axioms alternate_divisibility
#print axioms triangular_and_heptagonal

end A001566
