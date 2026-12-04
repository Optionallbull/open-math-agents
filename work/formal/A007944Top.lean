import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

namespace A007944Top

/-- A representation of the even target 2p - 2d by prime offsets from p. -/
def Covers (p d : ℕ) : Prop :=
  ∃ j k : ℕ, j ≤ k ∧ j + k = d ∧ (p - 2 * j).Prime ∧ (p - 2 * k).Prime

private theorem prime_mod_ne_zero {d n : ℕ}
    (hd : 1 < d) (hnd : d < n) (hn : n.Prime) : n % d ≠ 0 := by
  intro h
  rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with hd1 | hdn <;> omega

/-- Four covered deficits force five particular odd primes. -/
theorem forced_offsets {p : ℕ} (hp : p.Prime) (hlarge : 25 < p)
    (h1 : Covers p 1) (h3 : Covers p 3) (h5 : Covers p 5) (h11 : Covers p 11) :
    (p - 2).Prime ∧ (p - 6).Prime ∧ (p - 8).Prime ∧ (p - 20).Prime := by
  have hp2 : (p - 2).Prime := by
    obtain ⟨j, k, horder, hsum, _, hk⟩ := h1
    have heq : k = 1 := by omega
    rw [heq] at hk
    exact hk
  have hp0mod3 := prime_mod_ne_zero (d := 3) (by decide) (by omega) hp
  have hp2mod3 := prime_mod_ne_zero (d := 3) (by decide) (by omega) hp2
  have hmod3 : p % 3 = 1 := by omega
  have hnot4 : ¬ (p - 4).Prime := fun h =>
    prime_mod_ne_zero (d := 3) (by decide) (by omega) h (by omega)
  have hnot10 : ¬ (p - 10).Prime := fun h =>
    prime_mod_ne_zero (d := 3) (by decide) (by omega) h (by omega)
  have hp6 : (p - 6).Prime := by
    obtain ⟨j, k, horder, hsum, _, hk⟩ := h3
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · have heq : k = 3 := by omega
      rw [heq] at hk
      exact hk
    · have heq : k = 2 := by omega
      rw [heq] at hk
      exact (hnot4 hk).elim
  have hp8 : (p - 8).Prime := by
    obtain ⟨j, k, horder, hsum, hj, hk⟩ := h5
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have heq : k = 5 := by omega
      rw [heq] at hk
      exact (hnot10 hk).elim
    · have heq : k = 4 := by omega
      rw [heq] at hk
      exact hk
    · exact (hnot4 hj).elim
  refine ⟨hp2, hp6, hp8, ?_⟩
  have hp0mod5 := prime_mod_ne_zero (d := 5) (by decide) (by omega) hp
  have hp2mod5 := prime_mod_ne_zero (d := 5) (by decide) (by omega) hp2
  have hp6mod5 := prime_mod_ne_zero (d := 5) (by decide) (by omega) hp6
  have hp8mod5 := prime_mod_ne_zero (d := 5) (by decide) (by omega) hp8
  have hmod5 : p % 5 = 4 := by
    have hcases : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
      omega
    rcases hcases with h | h | h | h | h
    · exact (hp0mod5 h).elim
    · exact (hp6mod5 (by omega)).elim
    · exact (hp2mod5 (by omega)).elim
    · exact (hp8mod5 (by omega)).elim
    · exact h
  obtain ⟨j, k, horder, hsum, hj, hk⟩ := h11
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : k = 11 := by omega
    rw [heq] at hk
    exact (prime_mod_ne_zero (d := 3) (by decide) (by omega) hk (by omega)).elim
  · have heq : k = 10 := by omega
    rw [heq] at hk
    exact hk
  · exact (hnot4 hj).elim
  · have heq : k = 8 := by omega
    rw [heq] at hk
    exact (prime_mod_ne_zero (d := 3) (by decide) (by omega) hk (by omega)).elim
  · have heq : k = 7 := by omega
    rw [heq] at hk
    exact (prime_mod_ne_zero (d := 5) (by decide) (by omega) hk (by omega)).elim
  · exact (hnot10 hj).elim

#print axioms forced_offsets

end A007944Top
