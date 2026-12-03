import Lean

set_option autoImplicit false

namespace A400171

theorem prefix_residue (p earlier weight exponent tail : Nat) :
    (earlier + exponent * weight + p * tail) % p =
      (earlier + exponent * weight) % p := by
  rw [Nat.add_mod (earlier + exponent * weight) (p * tail) p]
  simp


theorem derivative_residue (p exponent cofactor tail : Nat) :
    (exponent * cofactor + p * tail) % p =
      (exponent * cofactor) % p := by
  simpa using prefix_residue p 0 cofactor exponent tail


/-- If a weight has an explicit inverse modulo p, two prefix congruences
with exponents in the canonical range determine the same exponent. -/
theorem prefix_exponent_unique
    (p earlier weight inverse e f : Nat)
    (hp : 0 < p) (he : e < p) (hf : f < p)
    (hinv : (weight * inverse) % p = 1)
    (heq : (earlier + e * weight) % p = 0)
    (hfq : (earlier + f * weight) % p = 0) :
    e = f := by
  have heq' : (earlier % p + (e * weight) % p) % p = 0 := by
    rw [← Nat.add_mod]
    exact heq
  have hfq' : (earlier % p + (f * weight) % p) % p = 0 := by
    rw [← Nat.add_mod]
    exact hfq
  have ha : earlier % p < p := Nat.mod_lt earlier hp
  have hew : (e * weight) % p < p := Nat.mod_lt (e * weight) hp
  have hfw : (f * weight) % p < p := Nat.mod_lt (f * weight) hp
  have hweighted : (e * weight) % p = (f * weight) % p := by
    by_cases heSum : earlier % p + (e * weight) % p < p
    · have heZero : earlier % p + (e * weight) % p = 0 := by
        rwa [Nat.mod_eq_of_lt heSum] at heq'
      by_cases hfSum : earlier % p + (f * weight) % p < p
      · have hfZero : earlier % p + (f * weight) % p = 0 := by
          rwa [Nat.mod_eq_of_lt hfSum] at hfq'
        omega
      · have hfLe : p ≤ earlier % p + (f * weight) % p :=
          Nat.le_of_not_gt hfSum
        have hfSubLt : earlier % p + (f * weight) % p - p < p := by
          omega
        rw [Nat.mod_eq_sub_mod hfLe, Nat.mod_eq_of_lt hfSubLt] at hfq'
        omega
    · have heLe : p ≤ earlier % p + (e * weight) % p :=
        Nat.le_of_not_gt heSum
      have heSubLt : earlier % p + (e * weight) % p - p < p := by
        omega
      rw [Nat.mod_eq_sub_mod heLe, Nat.mod_eq_of_lt heSubLt] at heq'
      by_cases hfSum : earlier % p + (f * weight) % p < p
      · have hfZero : earlier % p + (f * weight) % p = 0 := by
          rwa [Nat.mod_eq_of_lt hfSum] at hfq'
        omega
      · have hfLe : p ≤ earlier % p + (f * weight) % p :=
          Nat.le_of_not_gt hfSum
        have hfSubLt : earlier % p + (f * weight) % p - p < p := by
          omega
        rw [Nat.mod_eq_sub_mod hfLe, Nat.mod_eq_of_lt hfSubLt] at hfq'
        omega
  have cancel (x : Nat) (hx : x < p) :
      (((x * weight) % p) * inverse) % p = x := by
    calc
      (((x * weight) % p) * inverse) % p =
          (((x * weight) % p) * (inverse % p)) % p := by
            rw [Nat.mul_mod]
            simp only [Nat.mod_mod]
      _ = (x * weight * inverse) % p := by
            exact (Nat.mul_mod (x * weight) inverse p).symm
      _ = (x * (weight * inverse)) % p := by rw [Nat.mul_assoc]
      _ = ((x % p) * ((weight * inverse) % p)) % p := by
            exact Nat.mul_mod x (weight * inverse) p
      _ = x := by simp [hinv, Nat.mod_eq_of_lt hx]
  have hc := congrArg (fun n => (n * inverse) % p) hweighted
  rw [cancel e he, cancel f hf] at hc
  exact hc

theorem three_cannot_repeat (earlier tail quotient : Nat) (he : earlier ≤ 1) :
    earlier + 4 + 3 * tail ≠ 3 * quotient := by
  omega

theorem five_repeated_exponents (s2 s3 exponent tail quotient : Nat)
    (h2 : s2 ≤ 1) (h3 : s3 ≤ 1) (he : 2 ≤ exponent) (hp : exponent < 5)
    (h : s2 + 2 * s3 + 6 * exponent + 5 * tail = 5 * quotient) :
    (exponent = 2 ∧ s2 = 1 ∧ s3 = 1) ∨
      (exponent = 3 ∧ s2 = 0 ∧ s3 = 1) ∨
      (exponent = 4 ∧ s2 = 1 ∧ s3 = 0) := by
  have hmod : (s2 + 2 * s3 + 6 * exponent) % 5 = 0 := by
    have hprefix := prefix_residue 5 (s2 + 2 * s3) 6 exponent tail
    rw [Nat.mul_comm exponent 6, h] at hprefix
    simpa using hprefix.symm
  have hs2 : s2 = 0 ∨ s2 = 1 := by omega
  have hs3 : s3 = 0 ∨ s3 = 1 := by omega
  have hexp : exponent = 2 ∨ exponent = 3 ∨ exponent = 4 := by omega
  rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
    rcases hexp with rfl | rfl | rfl <;> simp_all


/-- In an equality case, if 7 is repeated, the prefix congruences at 3, 5,
and 7 leave exactly nine possible exponent patterns below and at 7.
The tuple order in each case is (v₇, v₂, v₃, v₅). -/
theorem seven_repeated_exponents
    (e2 e3 e5 e7 tail quotient : Nat)
    (h2 : e2 ≤ 1) (h3 : e3 ≤ 1) (h5bound : e5 < 5)
    (h7lo : 2 ≤ e7) (h7hi : e7 < 7)
    (h5 : 2 ≤ e5 →
      (e5 = 2 ∧ e2 = 1 ∧ e3 = 1) ∨
      (e5 = 3 ∧ e2 = 0 ∧ e3 = 1) ∨
      (e5 = 4 ∧ e2 = 1 ∧ e3 = 0))
    (h : e2 + 2 * e3 + 6 * e5 + 30 * e7 + 7 * tail = 7 * quotient) :
    (e7 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 0) ∨
    (e7 = 3 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 1) ∨
    (e7 = 3 ∧ e2 = 1 ∧ e3 = 0 ∧ e5 = 0) ∨
    (e7 = 3 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 2) ∨
    (e7 = 4 ∧ e2 = 0 ∧ e3 = 0 ∧ e5 = 1) ∨
    (e7 = 4 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 3) ∨
    (e7 = 5 ∧ e2 = 1 ∧ e3 = 0 ∧ e5 = 4) ∨
    (e7 = 6 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 0) ∨
    (e7 = 6 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 1) := by
  have hmod : (e2 + 2 * e3 + 6 * e5 + 30 * e7) % 7 = 0 := by
    have hprefix :=
      prefix_residue 7 (e2 + 2 * e3 + 6 * e5) 30 e7 tail
    rw [Nat.mul_comm e7 30, h] at hprefix
    simpa using hprefix.symm
  have he2 : e2 = 0 ∨ e2 = 1 := by omega
  have he3 : e3 = 0 ∨ e3 = 1 := by omega
  have he5 : e5 = 0 ∨ e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 := by omega
  have he7 : e7 = 2 ∨ e7 = 3 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 := by omega
  rcases he2 with rfl | rfl <;>
    rcases he3 with rfl | rfl <;>
    rcases he5 with rfl | rfl | rfl | rfl | rfl <;>
    rcases he7 with rfl | rfl | rfl | rfl | rfl <;>
    simp_all


/-- Adding the necessary condition for a singleton factor 3 removes the
first of the three repeated-5 profiles. -/
theorem five_repeated_exponents_with_singletons
    (s2 s3 exponent tail quotient : Nat)
    (h2 : s2 ≤ 1) (h3 : s3 ≤ 1) (he : 2 ≤ exponent) (hp : exponent < 5)
    (h3single : s3 = 1 → (s2 + 2) % 3 ≠ 0)
    (h : s2 + 2 * s3 + 6 * exponent + 5 * tail = 5 * quotient) :
    (exponent = 3 ∧ s2 = 0 ∧ s3 = 1) ∨
      (exponent = 4 ∧ s2 = 1 ∧ s3 = 0) := by
  rcases five_repeated_exponents s2 s3 exponent tail quotient
      h2 h3 he hp h with hcase | hcase | hcase
  · rcases hcase with ⟨rfl, rfl, rfl⟩
    have hbad := h3single rfl
    simp at hbad
  · exact Or.inl hcase
  · exact Or.inr hcase


/-- With the singleton-3 condition, only six of the nine repeated-7
profiles survive.  Tuple order is (v₇, v₂, v₃, v₅). -/
theorem seven_repeated_exponents_with_singletons
    (e2 e3 e5 e7 tail quotient : Nat)
    (h2 : e2 ≤ 1) (h3 : e3 ≤ 1) (h5bound : e5 < 5)
    (h7lo : 2 ≤ e7) (h7hi : e7 < 7)
    (h3single : e3 = 1 → (e2 + 2) % 3 ≠ 0)
    (h5 : 2 ≤ e5 →
      (e5 = 2 ∧ e2 = 1 ∧ e3 = 1) ∨
      (e5 = 3 ∧ e2 = 0 ∧ e3 = 1) ∨
      (e5 = 4 ∧ e2 = 1 ∧ e3 = 0))
    (h : e2 + 2 * e3 + 6 * e5 + 30 * e7 + 7 * tail = 7 * quotient) :
    (e7 = 3 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 1) ∨
    (e7 = 3 ∧ e2 = 1 ∧ e3 = 0 ∧ e5 = 0) ∨
    (e7 = 4 ∧ e2 = 0 ∧ e3 = 0 ∧ e5 = 1) ∨
    (e7 = 4 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 3) ∨
    (e7 = 5 ∧ e2 = 1 ∧ e3 = 0 ∧ e5 = 4) ∨
    (e7 = 6 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 0) := by
  rcases seven_repeated_exponents e2 e3 e5 e7 tail quotient
      h2 h3 h5bound h7lo h7hi h5 h with
      hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp_all


def elevenPatterns : List (Nat × Nat × Nat × Nat × Nat) := [
  (3, 0, 0, 0, 1),
  (5, 0, 0, 1, 0),
  (8, 0, 0, 1, 1),
  (6, 0, 0, 1, 4),
  (9, 0, 1, 0, 0),
  (5, 0, 1, 0, 6),
  (3, 0, 1, 1, 0),
  (6, 0, 1, 1, 1),
  (2, 0, 1, 3, 0),
  (5, 0, 1, 3, 1),
  (3, 0, 1, 3, 4),
  (10, 1, 0, 0, 0),
  (2, 1, 0, 0, 1),
  (8, 1, 0, 0, 3),
  (4, 1, 0, 1, 0),
  (7, 1, 0, 1, 1),
  (8, 1, 0, 4, 0),
  (8, 1, 1, 0, 0),
  (3, 1, 1, 0, 2),
  (2, 1, 1, 1, 0),
  (5, 1, 1, 1, 1),
  (9, 1, 1, 1, 6),
  (7, 1, 1, 2, 0),
  (10, 1, 1, 2, 1),
  (5, 1, 1, 2, 3)
]

set_option maxHeartbeats 0 in
/-- If 11 is repeated in an equality case, the preceding restrictions and
the prefix congruence modulo 11 leave exactly these 25 exponent profiles.
Tuple order is (v₁₁, v₂, v₃, v₅, v₇). -/
theorem eleven_repeated_exponents
    (e2 e3 e5 e7 e11 tail quotient : Nat)
    (h2 : e2 ≤ 1) (h3 : e3 ≤ 1) (h5bound : e5 < 5) (h7bound : e7 < 7)
    (h11lo : 2 ≤ e11) (h11hi : e11 < 11)
    (h5 : 2 ≤ e5 →
      (e5 = 2 ∧ e2 = 1 ∧ e3 = 1) ∨
      (e5 = 3 ∧ e2 = 0 ∧ e3 = 1) ∨
      (e5 = 4 ∧ e2 = 1 ∧ e3 = 0))
    (h7 : 2 ≤ e7 →
      (e7 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 0) ∨
      (e7 = 3 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 1) ∨
      (e7 = 3 ∧ e2 = 1 ∧ e3 = 0 ∧ e5 = 0) ∨
      (e7 = 3 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 2) ∨
      (e7 = 4 ∧ e2 = 0 ∧ e3 = 0 ∧ e5 = 1) ∨
      (e7 = 4 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 3) ∨
      (e7 = 5 ∧ e2 = 1 ∧ e3 = 0 ∧ e5 = 4) ∨
      (e7 = 6 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 0) ∨
      (e7 = 6 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 1))
    (h : e2 + 2 * e3 + 6 * e5 + 30 * e7 + 210 * e11 + 11 * tail =
      11 * quotient) :
    (e11, e2, e3, e5, e7) ∈ elevenPatterns := by
  have hmod : (e2 + 2 * e3 + 6 * e5 + 30 * e7 + 210 * e11) % 11 = 0 := by
    have hprefix :=
      prefix_residue 11 (e2 + 2 * e3 + 6 * e5 + 30 * e7) 210 e11 tail
    rw [Nat.mul_comm e11 210, h] at hprefix
    simpa using hprefix.symm
  have he2 : e2 = 0 ∨ e2 = 1 := by omega
  have he3 : e3 = 0 ∨ e3 = 1 := by omega
  have he5 : e5 = 0 ∨ e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 := by omega
  have he7 : e7 = 0 ∨ e7 = 1 ∨ e7 = 2 ∨ e7 = 3 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 := by
    omega
  have he11 :
      e11 = 2 ∨ e11 = 3 ∨ e11 = 4 ∨ e11 = 5 ∨ e11 = 6 ∨
      e11 = 7 ∨ e11 = 8 ∨ e11 = 9 ∨ e11 = 10 := by
    omega
  rcases he2 with rfl | rfl <;>
    rcases he3 with rfl | rfl <;>
    rcases he5 with rfl | rfl | rfl | rfl | rfl <;>
    rcases he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [elevenPatterns]


def elevenSingletonPatterns : List (Nat × Nat × Nat × Nat × Nat) := [
  (3, 0, 0, 0, 1),
  (5, 0, 0, 1, 0),
  (8, 0, 0, 1, 1),
  (6, 0, 0, 1, 4),
  (9, 0, 1, 0, 0),
  (5, 0, 1, 0, 6),
  (3, 0, 1, 1, 0),
  (6, 0, 1, 1, 1),
  (2, 0, 1, 3, 0),
  (5, 0, 1, 3, 1),
  (3, 0, 1, 3, 4),
  (10, 1, 0, 0, 0),
  (2, 1, 0, 0, 1),
  (8, 1, 0, 0, 3),
  (4, 1, 0, 1, 0),
  (7, 1, 0, 1, 1),
  (8, 1, 0, 4, 0)
]

/-- The singleton-3 condition removes exactly the eight repeated-11
profiles with both 2 and 3 present. -/
theorem eleven_patterns_pruned_by_singleton_three
    (e11 e2 e3 e5 e7 : Nat)
    (h3single : e3 = 1 → (e2 + 2) % 3 ≠ 0)
    (hprofiles : (e11, e2, e3, e5, e7) ∈ elevenPatterns) :
    (e11, e2, e3, e5, e7) ∈ elevenSingletonPatterns := by
  simp [elevenPatterns] at hprofiles
  rcases hprofiles with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp_all [elevenSingletonPatterns]

theorem eleven_singleton_patterns_length :
    elevenSingletonPatterns.length = 17 := by
  decide

set_option maxRecDepth 10000 in
theorem eleven_singleton_patterns_nodup :
    elevenSingletonPatterns.Nodup := by
  decide


def thirteenPatterns : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  (7, 1, 0, 0, 0, 0),
  (8, 1, 0, 0, 0, 1),
  (9, 3, 0, 0, 0, 1),
  (8, 0, 0, 0, 1, 0),
  (2, 1, 0, 0, 1, 0),
  (4, 5, 0, 0, 1, 0),
  (9, 0, 0, 0, 1, 1),
  (3, 1, 0, 0, 1, 1),
  (12, 0, 0, 0, 1, 4),
  (6, 1, 0, 0, 1, 4),
  (2, 6, 0, 0, 1, 4),
  (7, 0, 0, 1, 0, 0),
  (5, 9, 0, 1, 0, 0),
  (8, 0, 0, 1, 0, 1),
  (2, 1, 0, 1, 0, 1),
  (7, 1, 0, 1, 0, 6),
  (9, 5, 0, 1, 0, 6),
  (2, 0, 0, 1, 1, 0),
  (9, 1, 0, 1, 1, 0),
  (10, 3, 0, 1, 1, 0),
  (3, 0, 0, 1, 1, 1),
  (10, 1, 0, 1, 1, 1),
  (6, 6, 0, 1, 1, 1),
  (5, 0, 0, 1, 1, 3),
  (12, 1, 0, 1, 1, 3),
  (5, 0, 0, 1, 3, 0),
  (12, 1, 0, 1, 3, 0),
  (6, 2, 0, 1, 3, 0),
  (6, 0, 0, 1, 3, 1),
  (2, 5, 0, 1, 3, 1),
  (9, 0, 0, 1, 3, 4),
  (3, 1, 0, 1, 3, 4),
  (4, 3, 0, 1, 3, 4),
  (10, 0, 1, 0, 0, 0),
  (4, 1, 1, 0, 0, 0),
  (2, 10, 1, 0, 0, 0),
  (11, 0, 1, 0, 0, 1),
  (5, 1, 1, 0, 0, 1),
  (12, 2, 1, 0, 0, 1),
  (7, 1, 1, 0, 0, 3),
  (4, 8, 1, 0, 0, 3),
  (5, 0, 1, 0, 1, 0),
  (12, 1, 1, 0, 1, 0),
  (7, 4, 1, 0, 1, 0),
  (6, 0, 1, 0, 1, 1),
  (3, 7, 1, 0, 1, 1),
  (3, 0, 1, 0, 4, 0),
  (10, 1, 1, 0, 4, 0),
  (7, 8, 1, 0, 4, 0),
  (4, 0, 1, 0, 4, 1),
  (11, 1, 1, 0, 4, 1),
  (8, 0, 1, 0, 4, 5),
  (2, 1, 1, 0, 4, 5),
  (4, 0, 1, 1, 0, 0),
  (11, 1, 1, 1, 0, 0),
  (8, 8, 1, 1, 0, 0),
  (5, 0, 1, 1, 0, 1),
  (12, 1, 1, 1, 0, 1),
  (6, 0, 1, 1, 0, 2),
  (12, 0, 1, 1, 1, 0),
  (6, 1, 1, 1, 1, 0),
  (7, 1, 1, 1, 1, 1),
  (9, 5, 1, 1, 1, 1),
  (5, 0, 1, 1, 1, 6),
  (12, 1, 1, 1, 1, 6),
  (3, 9, 1, 1, 1, 6),
  (7, 0, 1, 1, 2, 0),
  (4, 7, 1, 1, 2, 0),
  (8, 0, 1, 1, 2, 1),
  (2, 1, 1, 1, 2, 1),
  (10, 0, 1, 1, 2, 3),
  (4, 1, 1, 1, 2, 3),
  (6, 5, 1, 1, 2, 3)
]


/-- The explicit factor-13 list has the claimed size and contains no
duplicate exponent profiles. -/
theorem thirteen_patterns_length : thirteenPatterns.length = 73 := by
  decide

set_option maxRecDepth 100000 in
theorem thirteen_patterns_nodup : thirteenPatterns.Nodup := by
  decide

/-- For the factor 13, the primorial weight 2310 has inverse 3 modulo 13,
so a fixed lower-prime prefix determines at most one exponent below 13. -/
theorem thirteen_prefix_exponent_unique
    (earlier e f : Nat) (he : e < 13) (hf : f < 13)
    (heq : (earlier + e * 2310) % 13 = 0)
    (hfq : (earlier + f * 2310) % 13 = 0) :
    e = f := by
  exact prefix_exponent_unique 13 earlier 2310 3 e f
    (by decide) he hf (by decide) heq hfq

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- If 13 is repeated in an equality case, the restrictions through 11
and the prefix congruence modulo 13 leave exactly these 73 profiles.
Tuple order is (v₁₃, v₁₁, v₂, v₃, v₅, v₇). -/
theorem thirteen_repeated_exponents
    (e2 e3 e5 e7 e11 e13 tail quotient : Nat)
    (h2 : e2 ≤ 1) (h3 : e3 ≤ 1) (h5bound : e5 < 5)
    (h7bound : e7 < 7) (h11bound : e11 < 11)
    (h13lo : 2 ≤ e13) (h13hi : e13 < 13)
    (h5 : 2 ≤ e5 →
      (e5 = 2 ∧ e2 = 1 ∧ e3 = 1) ∨
      (e5 = 3 ∧ e2 = 0 ∧ e3 = 1) ∨
      (e5 = 4 ∧ e2 = 1 ∧ e3 = 0))
    (h7 : 2 ≤ e7 →
      (e7 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 0) ∨
      (e7 = 3 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 1) ∨
      (e7 = 3 ∧ e2 = 1 ∧ e3 = 0 ∧ e5 = 0) ∨
      (e7 = 3 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 2) ∨
      (e7 = 4 ∧ e2 = 0 ∧ e3 = 0 ∧ e5 = 1) ∨
      (e7 = 4 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 3) ∨
      (e7 = 5 ∧ e2 = 1 ∧ e3 = 0 ∧ e5 = 4) ∨
      (e7 = 6 ∧ e2 = 0 ∧ e3 = 1 ∧ e5 = 0) ∨
      (e7 = 6 ∧ e2 = 1 ∧ e3 = 1 ∧ e5 = 1))
    (h11 : 2 ≤ e11 → (e11, e2, e3, e5, e7) ∈ elevenPatterns)
    (h : e2 + 2 * e3 + 6 * e5 + 30 * e7 + 210 * e11 +
        2310 * e13 + 13 * tail = 13 * quotient) :
    (e13, e11, e2, e3, e5, e7) ∈ thirteenPatterns := by
  have hmod :
      (e2 + 2 * e3 + 6 * e5 + 30 * e7 + 210 * e11 +
        2310 * e13) % 13 = 0 := by
    have hprefix :=
      prefix_residue 13
        (e2 + 2 * e3 + 6 * e5 + 30 * e7 + 210 * e11)
        2310 e13 tail
    rw [Nat.mul_comm e13 2310, h] at hprefix
    simpa using hprefix.symm
  have he2 : e2 = 0 ∨ e2 = 1 := by omega
  have he3 : e3 = 0 ∨ e3 = 1 := by omega
  have he5 : e5 = 0 ∨ e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 := by omega
  have he7 :
      e7 = 0 ∨ e7 = 1 ∨ e7 = 2 ∨ e7 = 3 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 := by
    omega
  have he11 : e11 = 0 ∨ e11 = 1 ∨ 2 ≤ e11 := by omega
  have he13 :
      e13 = 2 ∨ e13 = 3 ∨ e13 = 4 ∨ e13 = 5 ∨ e13 = 6 ∨
      e13 = 7 ∨ e13 = 8 ∨ e13 = 9 ∨ e13 = 10 ∨ e13 = 11 ∨ e13 = 12 := by
    omega
  rcases he11 with rfl | rfl | he11
  · rcases he2 with rfl | rfl <;>
      rcases he3 with rfl | rfl <;>
      rcases he5 with rfl | rfl | rfl | rfl | rfl <;>
      rcases he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [thirteenPatterns]
  · rcases he2 with rfl | rfl <;>
      rcases he3 with rfl | rfl <;>
      rcases he5 with rfl | rfl | rfl | rfl | rfl <;>
      rcases he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [thirteenPatterns]
  · have h11profile := h11 he11
    simp [elevenPatterns] at h11profile
    rcases h11profile with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
      rcases he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [thirteenPatterns]

end A400171
