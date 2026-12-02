import Lean

set_option autoImplicit false

namespace A000009

def Bridges (values : List Nat) (lo hi : Nat) : Prop :=
  ∀ x, lo ≤ x → x < hi → ∃ a, a ∈ values ∧ x < a ∧ a ≤ 2 * x

theorem bridges_nil (lo : Nat) : Bridges [] lo lo := by
  intro x hlo hhi
  omega

theorem bridges_cons (values : List Nat) (lo a hi : Nat)
    (hgap : a ≤ 2 * lo) (htail : Bridges values a hi) :
    Bridges (a :: values) lo hi := by
  intro x hlo hhi
  by_cases h : x < a
  · exact ⟨a, by simp, h, by omega⟩
  · obtain ⟨w, hw, hxw, hwx⟩ := htail x (by omega) hhi
    exact ⟨w, by simp [hw], hxw, hwx⟩

def Clean (q : Nat → Nat) (a : Nat) : Prop :=
  ∀ i, 18 ≤ q i → 2 * q i ≤ a → ¬ q i ∣ a

theorem incomparable_of_clean (q : Nat → Nat) (i b : Nat)
    (hsmall : 18 ≤ q i) (hlt : q i < b) (hclean : Clean q b) :
    (¬ q i ∣ b) ∧ (¬ b ∣ q i) := by
  constructor
  · intro hdiv
    obtain ⟨k, hk⟩ := hdiv
    have hk2 : 2 ≤ k := by
      by_cases h : 2 ≤ k
      · exact h
      · have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl <;> simp_all <;> omega
    have hab : 2 * q i ≤ b := by
      rw [hk, Nat.mul_comm 2 (q i)]
      exact Nat.mul_le_mul_left (q i) hk2
    exact hclean i hsmall hab ⟨k, hk⟩
  · intro h
    have hle := Nat.le_of_dvd (by omega : 0 < q i) h
    omega

inductive Subsum : List Nat → Nat → Prop
  | nil : Subsum [] 0
  | skip {a x : Nat} {xs : List Nat} : Subsum xs x → Subsum (a :: xs) x
  | take {a x : Nat} {xs : List Nat} : Subsum xs x → Subsum (a :: xs) (a + x)

theorem extend_coverage (xs : List Nat) (lo hi a : Nat)
    (hcover : ∀ x, lo ≤ x → x ≤ hi → Subsum xs x)
    (hgap : lo + a ≤ hi + 1) :
    ∀ x, lo ≤ x → x ≤ hi + a → Subsum (a :: xs) x := by
  intro x hlo hhi
  by_cases h : x ≤ hi
  · exact .skip (hcover x hlo h)
  · have heq : a + (x - a) = x := by omega
    rw [← heq]
    exact .take (hcover (x - a) (by omega) (by omega))

end A000009
