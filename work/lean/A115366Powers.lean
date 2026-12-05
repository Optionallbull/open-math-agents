import Lean

set_option autoImplicit false

namespace A115366

theorem quadratic_discriminant (k : Nat) :
    (2 * k + 3)^2 = 4 * (k^2 + 3 * k + 1) + 5 := by
  have quadratic : (2 * k) * (2 * k) = 4 * (k * k) := by
    calc
      (2 * k) * (2 * k) = (2 * 2) * (k * k) := by ac_rfl
      _ = 4 * (k * k) := rfl
  have linear : (2 * k) * 3 = 6 * k := by
    calc
      (2 * k) * 3 = (2 * 3) * k := by ac_rfl
      _ = 6 * k := rfl
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, quadratic, linear]
  omega

theorem cube_at_thirty_five : (35 : Nat)^2 + 3 * 35 + 1 = 11^3 := by
  decide +kernel

theorem positive_index_from_mordell_table (k b : Nat) (hk : 1 ≤ k)
    (points : (4 * b = 1 ∧ 4 * (2 * k + 3) = 9) ∨
      (4 * b = 4 ∧ 4 * (2 * k + 3) = 12) ∨
      (4 * b = 44 ∧ 4 * (2 * k + 3) = 292)) :
    k = 35 ∧ b = 11 := by
  rcases points with h | h | h <;> omega

end A115366
