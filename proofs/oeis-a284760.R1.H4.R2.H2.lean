import OMAReductions.R_oeis_a284760_R1_H4_R2

open Finset

private abbrev IntegralAt (p : ℕ) [Fact p.Prime] (q : ℚ) : Prop :=
  Rat.padicValuation p q ≤ 1

private lemma integral_nat (p n : ℕ) [Fact p.Prime] :
    IntegralAt p (n : ℚ) := by
  exact_mod_cast Int.padicValuation_le_one p (n : ℤ)

private lemma integralAt_nat_inv (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (h : n < p) :
    IntegralAt p (n : ℚ)⁻¹ := by
  apply Rat.padicValuation_le_one_iff.mpr
  rw [Rat.inv_natCast_den_of_pos hn]
  exact fun hd => (not_le_of_gt h) (Nat.le_of_dvd hn hd)

private lemma integral_mul {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : IntegralAt p x) (hy : IntegralAt p y) : IntegralAt p (x * y) := by
  exact ((Rat.padicValuation p).map_mul x y).trans_le (mul_le_one' hx hy)

private lemma integral_bernoulli (p i : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (hi : i + 1 < p) : IntegralAt p (bernoulli i) := by
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | ho
  · have he : i = 2 * m := by omega
    subst i
    let s := (range (2 * m + 2)).filter (fun r => r.Prime ∧ (r - 1) ∣ 2 * m)
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
    change (z : ℚ) = bernoulli (2 * m) + ∑ r ∈ s, (1 : ℚ) / r at hz
    have hs : IntegralAt p (∑ r ∈ s, (1 : ℚ) / r) := by
      apply (Rat.padicValuation p).map_sum_le
      intro r hr
      have ⟨hrlt, hrprime, _⟩ := mem_filter.mp hr
      rw [one_div]
      exact integralAt_nat_inv p r hrprime.pos (by have := mem_range.mp hrlt; omega)
    have heq : bernoulli (2 * m) = (z : ℚ) - ∑ r ∈ s, (1 : ℚ) / r := by
      linarith only [hz]
    rw [he, heq]
    exact (Rat.padicValuation p).map_sub_le (Int.padicValuation_le_one p z) hs
  · by_cases h : i = 1
    · subst i
      have h₂ := integralAt_nat_inv p 2 (by decide) (by omega)
      simpa [bernoulli_one, one_div] using h₂
    · have hgt : 1 < i := by
        obtain ⟨j, hj⟩ := ho
        omega
      rw [bernoulli_eq_zero_of_odd ho hgt]
      simp [IntegralAt]

private lemma den_mul_rat (q : ℚ) : (q.den : ℚ) * q = q.num := by
  rw [mul_comm]
  exact ((div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp (Rat.num_div_den q)).symm

private lemma int_dvd_of_integral_factor {p : ℕ} [Fact p.Prime] (z : ℤ) (q : ℚ)
    (hq : IntegralAt p q) (he : (z : ℚ) = (p : ℚ) ^ 3 * q) : (p : ℤ) ^ 3 ∣ z := by
  have he' : z * (q.den : ℤ) = (p : ℤ) ^ 3 * q.num := by
    exact_mod_cast (show (z : ℚ) * q.den = (p : ℚ) ^ 3 * (q.num : ℚ) by
      rw [he, mul_assoc, mul_comm q, den_mul_rat])
  have hc : (p ^ 3).Coprime q.den :=
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr
      (Rat.padicValuation_le_one_iff.mp hq)).pow_left _
  have hg : Int.gcd ((p : ℤ) ^ 3) (q.den : ℤ) = 1 := by
    rw [← Int.natCast_pow, Int.gcd_natCast_natCast]
    exact hc
  exact Int.dvd_of_dvd_mul_left_of_gcd_one ⟨q.num, he'⟩ hg

theorem OMA.solution : OMA.R_oeis_a284760_R1_H4_R2.H2 := by
  intro p hp h7
  let : Fact p.Prime := ⟨hp⟩
  let k := p - 3
  have hk : 4 ≤ k := by dsimp [k]; omega
  have hklt : k + 1 < p := by dsimp [k]; omega
  have hpodd := hp.odd_of_ne_two (by omega)
  have hkodd : Odd (k - 1) := by
    obtain ⟨m, hm⟩ := hpodd
    use m - 2
    dsimp [k]
    omega
  let S : ℤ := ∑ i ∈ Ico 1 p, (i : ℤ) ^ k
  let term (i : ℕ) : ℚ :=
    bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k + 1 - i) / ((k : ℚ) + 1)
  let tail (i : ℕ) : ℚ :=
    bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k - 2 - i) / ((k : ℚ) + 1)
  let R : ℚ := ∑ i ∈ range (k - 1), tail i
  have hR : IntegralAt p R := by
    apply (Rat.padicValuation p).map_sum_le
    intro i hi
    have hi' := mem_range.mp hi
    rw [show tail i = bernoulli i * ((k + 1).choose i : ℚ) *
      (p : ℚ) ^ (k - 2 - i) * ((k : ℚ) + 1)⁻¹ from div_eq_mul_inv ..]
    exact integral_mul
      (integral_mul (integral_mul (integral_bernoulli p i h7 (by omega))
        (integral_nat p _)) (by exact_mod_cast integral_nat p (p ^ (k - 2 - i))))
      (by simpa only [Nat.cast_add, Nat.cast_one] using integralAt_nat_inv p (k + 1) (by omega) hklt)
  have hcastS : (S : ℚ) = ∑ i ∈ range p, (i : ℚ) ^ k := by
    dsimp [S]
    push_cast
    cases p <;> simp [Finset.sum_range_eq_add_Ico, show k ≠ 0 by omega]
  have hzero : term (k - 1) = 0 := by
    simp [term, bernoulli_eq_zero_of_odd hkodd (by omega)]
  have hlast : term k = (p : ℚ) * bernoulli k := by
    dsimp [term]
    rw [Nat.choose_succ_self_right, show k + 1 - k = 1 by omega, pow_one]
    push_cast
    have hne : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  have htail : (∑ i ∈ range (k - 1), term i) = (p : ℚ) ^ 3 * R := by
    dsimp [R]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    dsimp [term, tail]
    rw [show k + 1 - i = 3 + (k - 2 - i) by omega, pow_add]
    ring
  have hsum : (∑ i ∈ range k, term i) =
      (∑ i ∈ range (k - 1), term i) + term (k - 1) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, Finset.sum_range_succ]
  have hS : (S : ℚ) = (p : ℚ) * bernoulli k + (p : ℚ) ^ 3 * R := by
    rw [hcastS, sum_range_pow]
    change (∑ i ∈ range (k + 1), term i) = _
    rw [Finset.sum_range_succ, hsum, hzero, add_zero, hlast, htail, add_comm]
  let B := bernoulli k
  change (p : ℤ) ^ 3 ∣ (B.den : ℤ) * S - (p : ℤ) * B.num
  apply int_dvd_of_integral_factor _ ((B.den : ℚ) * R)
  · exact integral_mul (integral_nat p _) hR
  · push_cast
    rw [hS]
    change (B.den : ℚ) * ((p : ℚ) * B + (p : ℚ) ^ 3 * R) - (p : ℚ) * B.num = _
    calc
      _ = (p : ℚ) * ((B.den : ℚ) * B - B.num) + (p : ℚ) ^ 3 * ((B.den : ℚ) * R) := by ring
      _ = _ := by rw [den_mul_rat, sub_self, mul_zero, zero_add]
