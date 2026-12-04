import Lean

set_option autoImplicit false

namespace A105210

private theorem mul_gap (a b c : Nat) (ha : c ≤ a) (hb : c ≤ b) :
    c * (a + b) ≤ a * b + c * c := by
  have ha' : c + (a - c) = a := by omega
  have hb' : c + (b - c) = b := by omega
  calc
    c * (a + b) = c * ((c + (a - c)) + (c + (b - c))) := by rw [ha', hb']
    _ ≤ (c + (a - c)) * (c + (b - c)) + c * c := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm (a - c) c]
      omega
    _ = a * b + c * c := by rw [ha', hb']

private theorem sum_le_prod (factors : List Nat) :
    (∀ p ∈ factors, 2 ≤ p) → factors.sum ≤ factors.prod := by
  induction factors with
  | nil => simp
  | cons p tail ih =>
    intro h
    have hp : 2 ≤ p := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    cases tail with
    | nil => simp
    | cons q rest =>
      have hq : 2 ≤ q := h q (by simp)
      have hs : 2 ≤ (q :: rest).sum := by simp only [List.sum_cons]; omega
      have hprod : 2 ≤ (q :: rest).prod := by omega
      have hgap := mul_gap p (q :: rest).prod 2 hp hprod
      change p + (q :: rest).sum ≤ p * (q :: rest).prod
      omega

theorem factored_step_bound (p s : Nat) (others : List Nat)
    (hp : 3 ≤ p) (hs : 3 ≤ s) (hothers : ∀ q ∈ others, 2 ≤ q)
    (hprod : others.prod ≤ s) :
    3 * (p * s + 1 + (p + others.sum)) ≤ 4 * (p * s) + 12 := by
  have hsum := sum_le_prod others hothers
  have hgap := mul_gap p s 3 hp hs
  omega

theorem twice_odd_prime_step (p : Nat) (hp : p % 2 = 1) :
    (2 * p + 1 + (2 + p)) % 6 = 0 := by
  omega

end A105210
