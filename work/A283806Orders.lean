import Mathlib

namespace A283806

/-- In a cover of all exponents for p + 2^j, every common multiple of the
orders at the other covering primes is a multiple of the order at p. -/
theorem order_dvd_other_period (S : Finset ℕ) (p j D : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hprime : ∀ q ∈ S, q.Prime)
    (hcover : ∀ r : ℕ, ∃ q ∈ S, (p + 2 ^ j) % q = 2 ^ r % q)
    (hperiod : ∀ q ∈ S, q ≠ p → orderOf (2 : ZMod q) ∣ D) :
    orderOf (2 : ZMod p) ∣ D := by
  obtain ⟨q, hq, hres⟩ := hcover (j + D)
  have hcast : (p : ZMod q) + (2 : ZMod q) ^ j = (2 : ZMod q) ^ (j + D) := by
    have h := (ZMod.natCast_eq_natCast_iff' (p + 2 ^ j) (2 ^ (j + D)) q).2 hres
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using h
  have hqp : q = p := by
    by_contra hne
    have hpow : (2 : ZMod q) ^ D = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hperiod q hq hne)
    rw [pow_add, hpow, mul_one] at hcast
    have hz : (p : ZMod q) = 0 := add_right_cancel (hcast.trans (zero_add _).symm)
    have hd := (ZMod.natCast_eq_zero_iff p q).mp hz
    exact hne ((hp.dvd_iff_eq (hprime q hq).ne_one).mp hd).symm
  subst q
  rw [ZMod.natCast_self, zero_add, pow_add] at hcast
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply mul_left_cancel₀ (pow_ne_zero j htwo)
  simpa only [mul_one] using hcast.symm

end A283806
