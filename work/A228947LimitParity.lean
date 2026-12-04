import Mathlib

set_option autoImplicit false

namespace A228947LimitParity

def geomSum (p e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), p ^ i

private theorem odd_pow (p i : ℕ) (hp : Odd p) : Odd (p ^ i) :=
  hp.pow

theorem geomSum_odd (p e : ℕ) (hp : Odd p) (he : Even e) :
    Odd (geomSum p e) := by
  unfold geomSum
  rw [Finset.odd_sum_iff_odd_card_odd]
  simpa [odd_pow p _ hp] using Even.add_one he

theorem product_geomSum_odd (support : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ support, Odd pe.1)
    (hexponent : ∀ pe ∈ support, Even pe.2) :
    Odd (support.map (fun pe => geomSum pe.1 pe.2)).prod := by
  induction support with
  | nil => exact odd_one
  | cons pe tail ih =>
      simp only [List.map_cons, List.prod_cons]
      apply Odd.mul
      · exact geomSum_odd pe.1 pe.2 (hprime pe (by simp)) (hexponent pe (by simp))
      · apply ih
        · intro x hx
          exact hprime x (by simp [hx])
        · intro x hx
          exact hexponent x (by simp [hx])

theorem product_geomSum_ne_twice (support : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ support, Odd pe.1)
    (hexponent : ∀ pe ∈ support, Even pe.2) (k : ℕ) :
    (support.map (fun pe => geomSum pe.1 pe.2)).prod ≠ 2 * k := by
  intro h
  have hodd := product_geomSum_odd support hprime hexponent
  rw [Nat.odd_iff] at hodd
  rw [h, Nat.mul_mod] at hodd
  norm_num at hodd

end A228947LimitParity
