import OMAReductions.R_arxiv_2310_04164_R1

open Polynomial

theorem OMA.solution : OMA.R_arxiv_2310_04164_R1.H2 := by
  classical
  intro F _ f hs
  change ∃ forms : List (Polynomial F × Polynomial F × Polynomial F),
    ∀ u v : Polynomial F,
      f.eval u - f.eval v =
        (forms.map (fun a => a.1 * u + a.2.1 * v + a.2.2)).prod at hs
  obtain ⟨forms, hsplit⟩ := hs
  let coeffBound (a : Polynomial F × Polynomial F × Polynomial F) : ℕ :=
    max a.1.natDegree (max a.2.1.natDegree a.2.2.natDegree)
  let s := forms.toFinset
  let b := max f.leadingCoeff.natDegree (s.sup coeffBound)
  refine ⟨b, le_max_left _ _, ?_⟩
  intro n u v p hu hv hp hpdeg hpu hpv
  let form (a : Polynomial F × Polynomial F × Polynomial F) : Polynomial F :=
    a.1 * u + a.2.1 * v + a.2.2
  have hd : p ∣ (forms.map form).prod := by
    rw [← hsplit u v]
    exact dvd_sub hpu hpv
  have hm : p ∣ (Multiset.map form (↑forms)).prod := hd
  obtain ⟨a, ha, hpa⟩ := hp.exists_mem_multiset_map_dvd hm
  have hab : coeffBound a ≤ b :=
    (Finset.le_sup (f := coeffBound) (List.mem_toFinset.mpr (by simpa using ha))).trans
      (le_max_right _ _)
  have h₁ : a.1.natDegree ≤ b := (le_max_left _ _).trans hab
  have h₂ : a.2.1.natDegree ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hab)
  have h₃ : a.2.2.natDegree ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hab)
  have hform : (form a).natDegree ≤ n + b := by
    have hb₁ := natDegree_mul_le_of_le h₁ hu
    have hb₂ := natDegree_mul_le_of_le h₂ hv
    rw [add_comm b n] at hb₁ hb₂
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hb₁ hb₂) (by omega)
  have hzero : form a = 0 := by
    by_contra hne
    exact (not_le_of_gt hpdeg) ((natDegree_le_of_dvd hpa hne).trans hform)
  apply sub_eq_zero.mp
  rw [hsplit u v]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨a, by simpa using ha, hzero⟩)
