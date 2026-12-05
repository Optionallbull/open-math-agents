import Mathlib

/-!
# A028870 has arbitrarily long intervals without a prime value

For every length there is an infinite arithmetic progression of starts at
which all the consecutive values of `k^2 - 2` over that length are composite.
This formalizes the composite-interval argument in `work/oeis-a028870.md`.
-/

namespace A028870

private lemma square_sub_two_gt (x : ℕ) (hx : 3 ≤ x) : x < x ^ 2 - 2 := by
  have hmul : 3 * x ≤ x * x := Nat.mul_le_mul_right x hx
  rw [pow_two]
  omega

private lemma fresh_prime {d : ℕ} (hd : Odd d) :
    ∃ p x : ℕ, p.Prime ∧ Odd p ∧ ¬ p ∣ d ∧ x ^ 2 ≡ 2 [MOD p] := by
  let x := 3 * d
  have hd0 : 0 < d := by obtain ⟨j, hj⟩ := hd; omega
  have hx : 3 ≤ x := by dsimp [x]; omega
  have hxOdd : Odd x := (show Odd (3 : ℕ) by decide).mul hd
  have hxPowOdd : Odd (x ^ 2) := hxOdd.pow
  have hbig := square_sub_two_gt x hx
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd (by omega : x ^ 2 - 2 ≠ 1)
  have hne : p ≠ 2 := by
    intro h
    subst p
    have hmod : (x ^ 2 - 2) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdiv
    obtain ⟨j, hj⟩ := hxPowOdd
    omega
  have hnot : ¬ p ∣ d := by
    intro hpd
    have hpx : p ∣ x := dvd_mul_of_dvd_right hpd 3
    have hpxx : p ∣ x ^ 2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hpx x
    have hpd2 := Nat.dvd_sub hpxx hdiv
    rw [show x ^ 2 - (x ^ 2 - 2) = 2 by omega] at hpd2
    exact hne ((Nat.dvd_prime Nat.prime_two).mp hpd2 |>.resolve_left hp.ne_one)
  exact ⟨p, x, hp, hp.odd_of_ne_two hne, hnot,
    ((Nat.modEq_iff_dvd' (show 2 ≤ x ^ 2 by omega)).2 hdiv).symm⟩

/-- Construct a common modulus whose residue imposes a prime divisor at every offset. -/
private lemma interval_residues (length : ℕ) :
    ∃ a d : ℕ, Odd d ∧ ∀ i < length,
      ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ (a + i) ^ 2 ≡ 2 [MOD p] := by
  induction length with
  | zero => exact ⟨0, 1, by decide, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ length ih =>
    obtain ⟨a, d, hd, hprev⟩ := ih
    obtain ⟨p, x, hp, hpOdd, hpNot, hx⟩ := fresh_prime hd
    let b := x + (p - length % p)
    let crt := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hpNot).symm a b
    refine ⟨crt.val, d * p, hd.mul hpOdd, ?_⟩
    intro i hi
    by_cases hlt : i < length
    · obtain ⟨q, hq, hqd, hmod⟩ := hprev i hlt
      refine ⟨q, hq, dvd_mul_of_dvd_left hqd p, ?_⟩
      exact (((crt.property.1.of_dvd hqd).add_right i).pow 2).trans hmod
    · have he : i = length := by omega
      subst i
      refine ⟨p, hp, dvd_mul_left p d, ?_⟩
      have hb : b + length ≡ x [MOD p] := by
        have hr : length % p < p := Nat.mod_lt _ hp.pos
        have heq : b + length % p = x + p := by dsimp [b]; omega
        calc
          b + length ≡ b + length % p [MOD p] :=
            (show length ≡ length % p [MOD p] by simp [Nat.ModEq]).add_left b
          _ = x + p := heq
          _ ≡ x [MOD p] := by simp [Nat.ModEq]
      exact (((crt.property.2.add_right length).trans hb).pow 2).trans hx

/-- All starts in an infinite arithmetic progression have a composite run. -/
theorem prime_free_starts (length : ℕ) :
    ∃ start period : ℕ, 0 < period ∧ ∀ t i : ℕ, i < length →
      ¬ Nat.Prime ((start + period * t + i) ^ 2 - 2) := by
  obtain ⟨a, d, hd, h⟩ := interval_residues length
  have hd0 : 0 < d := by obtain ⟨j, hj⟩ := hd; omega
  let start := a + d * (d + 3)
  refine ⟨start, d, hd0, ?_⟩
  intro t i hi
  obtain ⟨p, hp, hpd, hres⟩ := h i hi
  let k := start + d * t
  change ¬ Nat.Prime ((k + i) ^ 2 - 2)
  have hk : k ≡ a [MOD d] := by simp [k, start, Nat.ModEq]
  have hmul := Nat.mul_le_mul_right (d + 3) (show 1 ≤ d by omega)
  have hlarge : d + 3 ≤ k + i := by dsimp [k, start]; omega
  have hgt := square_sub_two_gt (k + i) (by omega)
  have hval : (k + i) ^ 2 ≡ 2 [MOD p] :=
    (((hk.of_dvd hpd).add_right i).pow 2).trans hres
  have hpD : p ≤ d := Nat.le_of_dvd hd0 hpd
  have hdiv := (Nat.modEq_iff_dvd' (show 2 ≤ (k + i) ^ 2 by omega)).1 hval.symm
  exact (Nat.not_prime_iff_exists_dvd_lt (by omega)).2 ⟨p, hdiv, hp.two_le, by omega⟩

end A028870
