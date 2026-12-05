import OMAReductions.R_oeis_a332242_R1

namespace OMA.R_oeis_a332242_R1_H1_R1

open OMA.S_oeis_a332242

private lemma nonzeroDigits_step (n : ℕ) :
    nonzeroDigits n = (if n % 10 = 0 then 0 else 1) + nonzeroDigits (n / 10) := by
  by_cases hn : n = 0
  · simp [hn, nonzeroDigits]
  · unfold nonzeroDigits
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)]
    by_cases h : n % 10 = 0 <;> simp [h, Nat.add_comm]

private lemma nonzeroDigits_split (n k : ℕ) :
    nonzeroDigits n = nonzeroDigits (n % 10 ^ k) + nonzeroDigits (n / 10 ^ k) := by
  induction k generalizing n with
  | zero => simp [nonzeroDigits, Nat.mod_one]
  | succ k ih =>
      rw [pow_succ', nonzeroDigits_step n, nonzeroDigits_step (n % (10 * 10 ^ k)),
        Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul,
        Nat.mod_mod_of_dvd _ (dvd_mul_right 10 (10 ^ k)),
        ih (n / 10)]
      omega

private def countDigitsSplit : ℕ → ℕ → ℕ
  | 0, n => nonzeroDigits n
  | d + 1, n =>
      if n < 10 then (if n = 0 then 0 else 1)
      else
        let base := 10 ^ (2 ^ d)
        countDigitsSplit d (n % base) + countDigitsSplit d (n / base)

private lemma countDigitsSplit_correct (d n : ℕ) :
    countDigitsSplit d n = nonzeroDigits n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
      rw [countDigitsSplit]
      split
      · rename_i hn
        rw [nonzeroDigits_step, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
        simp [nonzeroDigits]
      · dsimp only
        rw [ih, ih, ← nonzeroDigits_split]

private def checkFactorials : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len + 1, k, f =>
      (countDigitsSplit 16 f != k) && checkFactorials len (k + 1) (f * (k + 1))

private lemma checkFactorials_sound (len k : ℕ)
    (h : checkFactorials len k k.factorial = true) :
    ∀ m, k ≤ m → m < k + len → nonzeroDigits m.factorial ≠ m := by
  induction len generalizing k with
  | zero => omega
  | succ len ih =>
      intro m hm hml
      simp only [checkFactorials, Bool.and_eq_true] at h
      by_cases hmk : m = k
      · subst m
        simpa [bne_iff_ne, countDigitsSplit_correct] using h.1
      · apply ih (k + 1) _ m (by omega) (by omega)
        simpa [Nat.factorial_succ, Nat.mul_comm] using h.2

/-- The smaller factorials left after the checked prefix. -/
def H1 : Prop := ∀ k : ℕ, 256 < k → k ≤ 2000 → nonzeroDigits k.factorial ≠ k

/-- The larger factorials, checked independently of the preceding block. -/
def H2 : Prop := ∀ k : ℕ, 2000 < k → k ≤ 10000 → nonzeroDigits k.factorial ≠ k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma block_61 : checkFactorials 64 61 (61 : ℕ).factorial = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma block_125 : checkFactorials 64 125 (125 : ℕ).factorial = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma block_189 : checkFactorials 68 189 (189 : ℕ).factorial = true := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a332242_R1.H1 := by
  intro h₁ h₂ k hlow hhigh
  by_cases h125 : k < 125
  · exact checkFactorials_sound 64 61 block_61 k (by omega) (by omega)
  by_cases h189 : k < 189
  · exact checkFactorials_sound 64 125 block_125 k (by omega) (by omega)
  by_cases h257 : k < 257
  · exact checkFactorials_sound 68 189 block_189 k (by omega) (by omega)
  by_cases h2000 : k ≤ 2000
  · exact h₁ k (by omega) h2000
  · exact h₂ k (by omega) hhigh

end OMA.R_oeis_a332242_R1_H1_R1
