import Lean

set_option autoImplicit false

namespace A113213

private theorem subtract_remainder_divisible (x p : Nat) : p ∣ x - x % p := by
  refine ⟨x / p, ?_⟩
  have h := Nat.mod_add_div x p
  omega

theorem minus_factor (center offset p : Nat) (hle : offset ≤ center)
    (same : center % p = offset % p) : p ∣ center - offset := by
  have hc := Nat.mod_le center p
  have hm := Nat.mod_le offset p
  have hdiff : center - offset = (center - center % p) - (offset - offset % p) := by
    omega
  rw [hdiff]
  exact Nat.dvd_sub (subtract_remainder_divisible center p) (subtract_remainder_divisible offset p)

theorem plus_factor (center offset p : Nat) (same : center % p = 2 % p)
    (covered : p ∣ offset + 2) : p ∣ center + offset := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod, same, ← Nat.add_mod, Nat.add_comm 2 offset]
  exact Nat.dvd_iff_mod_eq_zero.mp covered

theorem proper_factor_from_cover (center offset p : Nat) (hp : 1 < p)
    (hsize : offset + p < center)
    (cover : center % p = offset % p ∨ (center % p = 2 % p ∧ p ∣ offset + 2)) :
    (1 < p ∧ p < center - offset ∧ p ∣ center - offset) ∨
      (1 < p ∧ p < center + offset ∧ p ∣ center + offset) := by
  rcases cover with same | ⟨same, covered⟩
  · exact Or.inl ⟨hp, by omega, minus_factor center offset p (by omega) same⟩
  · exact Or.inr ⟨hp, by omega, plus_factor center offset p same covered⟩

end A113213
