import Lean

set_option autoImplicit false

namespace A001146

private theorem add_le_mul_add_one (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    a + b ≤ a * b + 1 := by
  have ha' : 1 + (a - 1) = a := by omega
  have hb' : 1 + (b - 1) = b := by omega
  calc
    a + b = (1 + (a - 1)) + (1 + (b - 1)) := by rw [ha', hb']
    _ ≤ (1 + (a - 1)) * (1 + (b - 1)) + 1 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    _ = a * b + 1 := by rw [ha', hb']

theorem linear_cofactor_bound (D a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    D + 2 ≤ D * (a * b) + a + b := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hmul := Nat.mul_le_mul_left D hab
  simp only [Nat.mul_one] at hmul
  omega

theorem quadratic_cofactor_bound (D h a b : Nat)
    (ha : 0 < a) (hb : 0 < b) (hdvd : D ∣ a + b) (hprod : a * b < h * h) :
    D ≤ h * h := by
  have hsum : D ≤ a + b := Nat.le_of_dvd (by omega) hdvd
  have hab := add_le_mul_add_one a b ha hb
  omega

def cofactorResidueCount (t : Nat) : Nat :=
  (List.range 8).foldl (fun total a =>
    total + ((List.range 8).filter fun b =>
      (a + b) % 8 == (4 * t) % 8 && (a * b + t) % 8 == 0).length) 0

theorem cofactorResidues :
    (List.range 8).map cofactorResidueCount = [2, 0, 0, 0, 2, 4, 0, 0] := by
  decide +kernel

theorem quadratic_cofactor_bound_height_four (D h a b t : Nat)
    (ha : 0 < a) (hb : 0 < b) (ht : 4 ≤ t)
    (hs : a + b = D * t) (hprod : h * h = a * b + t) :
    4 * D + 3 ≤ h * h := by
  have hlarge := Nat.mul_le_mul_left D ht
  have hab := add_le_mul_add_one a b ha hb
  omega

end A001146
