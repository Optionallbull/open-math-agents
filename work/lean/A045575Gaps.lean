import Lean

set_option autoImplicit false

namespace A045575

theorem crossing_forces_large_subtrahend
    (p t q m : Nat) (hpt : t < p) (hdigits : p - q < t)
    (hp : m ∣ p) (ht : m ∣ t) : m < q := by
  have hpositive : 0 < p - t := by omega
  have hgap : m ≤ p - t := Nat.le_of_dvd hpositive (Nat.dvd_sub hp ht)
  omega

theorem power_gap (a b k : Nat) (hab : b < a) :
    a ^ k ≤ a ^ (k + 1) - b ^ (k + 1) := by
  have hsuccessor : b + 1 ≤ a := by omega
  have hpow := Nat.pow_le_pow_left (Nat.le_of_lt hab) k
  have hsum : b ^ (k + 1) + a ^ k ≤ a ^ (k + 1) := calc
    b ^ (k + 1) + a ^ k = b ^ k * b + a ^ k := by rw [Nat.pow_succ b k]
    _ ≤ a ^ k * b + a ^ k := Nat.add_le_add_right (Nat.mul_le_mul_right b hpow) _
    _ = a ^ k * (b + 1) := (Nat.mul_succ (a ^ k) b).symm
    _ ≤ a ^ k * a := Nat.mul_le_mul_left _ hsuccessor
    _ = a ^ (k + 1) := (Nat.pow_succ a k).symm
  omega

end A045575
