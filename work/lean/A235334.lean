import Lean

set_option autoImplicit false

namespace A235334

def SquareFactorSums (n : Nat) : Prop :=
  ∀ a b : Nat, 0 < a → 0 < b → a * b = n → ∃ s : Nat, s ^ 2 = a + b

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem factor_residues (a b s : Fin 32)
    (hprod : (a.val * b.val) % 32 = 3)
    (hsum : (a.val + b.val) % 32 = s.val ^ 2 % 32) :
    a.val % 16 = 1 ∨ a.val % 16 = 3 := by
  have check : ∀ a b s : Fin 32,
      (a.val * b.val) % 32 = 3 → (a.val + b.val) % 32 = s.val ^ 2 % 32 →
      a.val % 16 = 1 ∨ a.val % 16 = 3 := by decide +kernel
  exact check a b s hprod hsum

/-- Every positive divisor of a qualifying index congruent to 3 modulo 32
has residue 1 or 3 modulo 16. -/
theorem divisor_mod_sixteen (n d : Nat) (hn : 0 < n) (hmod : n % 32 = 3)
    (hsq : SquareFactorSums n) (hd : d ∣ n) : d % 16 = 1 ∨ d % 16 = 3 := by
  obtain ⟨q, hq⟩ := hd
  have hdpos : 0 < d := by cases d <;> simp_all
  have hqpos : 0 < q := by cases q <;> simp_all
  obtain ⟨s, hs⟩ := hsq d q hdpos hqpos hq.symm
  have hprod : (d % 32 * (q % 32)) % 32 = 3 := by
    rw [← Nat.mul_mod d q 32, ← hq, hmod]
  have hsum : (d % 32 + q % 32) % 32 = (s % 32) ^ 2 % 32 := by
    rw [← Nat.add_mod d q 32, ← Nat.pow_mod s 2 32, hs]
  have result := factor_residues ⟨d % 32, Nat.mod_lt _ (by decide)⟩
    ⟨q % 32, Nat.mod_lt _ (by decide)⟩ ⟨s % 32, Nat.mod_lt _ (by decide)⟩ hprod hsum
  change d % 32 % 16 = 1 ∨ d % 32 % 16 = 3 at result
  rwa [Nat.mod_mod_of_dvd d (by decide : 16 ∣ 32)] at result

private theorem odd_parameter_mod_thirty_two (u : Nat) (hu : u % 2 = 1) :
    (4 * u ^ 4 - 1) % 32 = 3 := by
  have check : ∀ t : Fin 32, t.val % 2 = 1 → (4 * t.val ^ 4) % 32 = 4 := by
    decide +kernel
  have oddResidue : u % 32 % 2 = 1 := by
    rwa [Nat.mod_mod_of_dvd u (by decide : 2 ∣ 32)]
  have h := check ⟨u % 32, Nat.mod_lt _ (by decide)⟩ oddResidue
  change (4 * (u % 32) ^ 4) % 32 = 4 at h
  have hprod : (4 * u ^ 4) % 32 = 4 := by
    rw [Nat.mul_mod 4 (u ^ 4) 32, Nat.pow_mod u 4 32, ← Nat.mul_mod 4 ((u % 32) ^ 4) 32]
    exact h
  omega

theorem odd_parameter_divisor (u d : Nat) (hu : u % 2 = 1)
    (hsq : SquareFactorSums (4 * u ^ 4 - 1)) (hd : d ∣ 4 * u ^ 4 - 1) :
    d % 16 = 1 ∨ d % 16 = 3 := by
  have hmod := odd_parameter_mod_thirty_two u hu
  exact divisor_mod_sixteen _ d (by omega) hmod hsq hd

/-- The factor pair with first factor 3 rules out both residue classes. -/
theorem excludes_parameter_mod_nine (u : Nat) (hu : u % 9 = 4 ∨ u % 9 = 5) :
    ¬ SquareFactorSums (4 * u ^ 4 - 1) := by
  have hpow : u ^ 4 % 9 = 4 := by
    rw [Nat.pow_mod]
    rcases hu with h | h <;> rw [h] <;> decide
  have hprod : (4 * u ^ 4) % 9 = 7 := by
    rw [Nat.mul_mod 4 (u ^ 4) 9, hpow]
  let n := 4 * u ^ 4 - 1
  have hn : n % 9 = 6 := by dsimp [n]; omega
  let q := n / 3
  have hq : q % 3 = 2 := by dsimp [q]; omega
  have hfactor : 3 * q = n := by dsimp [q]; omega
  intro hsq
  obtain ⟨s, hs⟩ := hsq 3 q (by decide) (by omega) hfactor
  have hres : s ^ 2 % 3 = 2 := by omega
  have check : ∀ t : Fin 3, t.val ^ 2 % 3 ≠ 2 := by decide
  rw [Nat.pow_mod] at hres
  exact check ⟨s % 3, Nat.mod_lt _ (by decide)⟩ hres

#print axioms odd_parameter_divisor
#print axioms excludes_parameter_mod_nine

end A235334
