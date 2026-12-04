import Lean

set_option autoImplicit false

namespace A228947

theorem ratio_obstruction (n totient sigma : Nat)
    (hn : 0 < n) (hratio : 5 * n ≤ 8 * totient)
    (hprod : sigma * totient < n * n) :
    sigma ≠ n + totient := by
  intro heq
  subst sigma
  have hsum : 13 * n ≤ 8 * (n + totient) := by omega
  have hmul := Nat.mul_le_mul hratio hsum
  have hleft : (5 * n) * (13 * n) = 65 * (n * n) := by grind
  have hright : (8 * totient) * (8 * (n + totient)) =
      64 * ((n + totient) * totient) := by grind
  rw [hleft, hright] at hmul
  have hn2 : 0 < n * n := Nat.mul_pos hn hn
  omega

def harmonicParts : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let (num, den) := harmonicParts n
    (num * (n + 1) + den, den * (n + 1))

theorem harmonic_24_bounds :
    5 * (harmonicParts 24).2 < 2 * (harmonicParts 24).1 ∧
      24 * (harmonicParts 24).1 < 91 * (harmonicParts 24).2 := by
  decide +kernel

def primeByTrial (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => d < 2 || n % d != 0)

def firstModFive : List Nat :=
  (List.range 242).filter (fun p => primeByTrial p && p % 5 == 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem first_mod_five :
    firstModFive = [11, 31, 41, 61, 71, 101, 131, 151, 181, 191, 211, 241] := by
  decide +kernel

theorem mod_five_product_bound :
    5 * (5 * firstModFive.foldl (· * ·) 1) <
      8 * (4 * firstModFive.foldl (fun x p => x * (p - 1)) 1) := by
  rw [first_mod_five]
  decide +kernel

#print axioms ratio_obstruction
#print axioms harmonic_24_bounds
#print axioms first_mod_five
#print axioms mod_five_product_bound

end A228947
