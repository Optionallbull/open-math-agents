import OMAStatements.S_oeis_a003277
import FormalConjectures.Wikipedia.AgohGiuga

set_option autoImplicit false

namespace A003277

open OMA.S_oeis_a003277

/-- The first odd cyclic number satisfies Michon's conjecture, witnessed by 561. -/
theorem one_case : ∃ m : ℕ, 1 ∣ m ∧ OMA.S_oeis_a003277.IsCarmichael m := by
  refine ⟨561, by simp, ?_⟩
  have h := AgohGiuga.isCarmichael_561
  constructor
  · norm_num
  constructor
  · norm_num
  intro b hb
  have hbpos : 1 ≤ b := by
    by_contra hn
    have : b = 0 := by omega
    subst b
    norm_num at hb
  have hf := h b hbpos hb.symm
  simp only [Nat.FermatPsp, Nat.ProbablePrime] at hf
  have hpow : 1 ≤ b ^ 560 := Nat.one_le_pow 560 b (by omega)
  exact ((Nat.modEq_iff_dvd' hpow).2 hf.1).symm

#print axioms one_case

end A003277
