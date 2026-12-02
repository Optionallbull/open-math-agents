import Lean

namespace A234246

private theorem pellPairs (bound : Nat) :
    ∃ n x y : Nat, bound < n ∧ 5 < n ∧ 0 < x ∧ 0 < y ∧
      x * x + 5 = 2 * n ∧ y * y + 19 = 4 * n := by
  induction bound with
  | zero => exact ⟨7, 3, 3, by decide, by decide, by decide, by decide, rfl, rfl⟩
  | succ bound ih =>
    obtain ⟨n, x, y, hb, hn, hx, hy, hx_square, hy_square⟩ := ih
    let extra := 4 * (x * x) + 6 * (x * y) + 2 * (y * y)
    have h_extra : 0 < extra := by
      have hx_pos : 0 < x * x := Nat.mul_pos hx hx
      dsimp [extra]
      omega
    refine ⟨n + extra, 3 * x + 2 * y, 4 * x + 3 * y,
      by omega, by omega, by omega, by omega, ?_, ?_⟩
    · have step : (3 * x + 2 * y) * (3 * x + 2 * y) = x * x + 2 * extra := by
        dsimp [extra]
        grind
      omega
    · have step : (4 * x + 3 * y) * (4 * x + 3 * y) = y * y + 4 * extra := by
        dsimp [extra]
        grind
      omega

def totient (d : Nat) : Nat :=
  ((List.range d).filter (fun k => Nat.gcd k d == 1)).length

/-- Arbitrarily large indices have two distinct witnesses with gaps 3 and 5. -/
theorem arbitrarilyLargeTwoWitnesses (bound : Nat) :
    ∃ n k l x y : Nat, bound < n ∧ 0 < k ∧ k < n ∧ 0 < l ∧ l < n ∧ k ≠ l ∧
      k * totient (n - k) + 1 = x * x ∧ l * totient (n - l) + 1 = y * y := by
  obtain ⟨n, x, y, hb, hn, _, _, hx, hy⟩ := pellPairs bound
  refine ⟨n, n - 3, n - 5, x, y, hb, by omega, by omega, by omega, by omega,
    by omega, ?_, ?_⟩
  · have gap : n - (n - 3) = 3 := by omega
    rw [gap, show totient 3 = 2 by decide, Nat.mul_comm (n - 3) 2]
    omega
  · have gap : n - (n - 5) = 5 := by omega
    rw [gap, show totient 5 = 4 by decide, Nat.mul_comm (n - 5) 4]
    omega

#print axioms arbitrarilyLargeTwoWitnesses

end A234246
