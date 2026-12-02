import Lean

set_option autoImplicit false

namespace A232616

theorem quartic_identity (t z : Int) :
    t ^ 4 + 4 * z ^ 4 =
      (t * t - 2 * t * z + 2 * z * z) * (t * t + 2 * t * z + 2 * z * z) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  grind

theorem power_gap (a b k : Nat) (hab : a + 1 ≤ b) :
    a ^ (k + 3) + (3 * a * a + 3 * a + 1) * a ^ k ≤ b ^ (k + 3) := by
  have hpoly : a ^ 3 + (3 * a * a + 3 * a + 1) = (a + 1) ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  have hc := Nat.pow_le_pow_left hab 3
  have hk := Nat.pow_le_pow_left (by omega : a ≤ b) k
  calc
    a ^ (k + 3) + (3 * a * a + 3 * a + 1) * a ^ k =
      (a ^ 3 + (3 * a * a + 3 * a + 1)) * a ^ k := by
        rw [Nat.pow_add a k 3]
        grind
    _ = (a + 1) ^ 3 * a ^ k := by rw [hpoly]
    _ ≤ b ^ 3 * b ^ k := Nat.mul_le_mul hc hk
    _ = b ^ (k + 3) := by rw [Nat.pow_add b k 3, Nat.mul_comm (b ^ k) (b ^ 3)]

theorem normalized_gap (a c t : Nat) (ha : 2 ≤ a) (hc : 1 ≤ c)
    (hpower : t * t < a * a * a * c) :
    4 * (t + 1) < (3 * a * a + 3 * a + 1) * c := by
  have hac : 2 ≤ a * c := by
    simpa using Nat.mul_le_mul ha hc
  have hcoef : 16 ≤ 9 * (a * c) := by omega
  have hmul := Nat.mul_le_mul_right (a * a * a * c) hcoef
  have hnorm : (9 * (a * c)) * (a * a * a * c) =
      (3 * a * a * c) * (3 * a * a * c) := by grind
  rw [hnorm] at hmul
  have hlarge := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left hpower (by decide : 0 < (16 : Nat))) hmul
  have hsmall : (4 * t) * (4 * t) = 16 * (t * t) := by grind
  rw [← hsmall] at hlarge
  have hlt : 4 * t < 3 * a * a * c := by
    by_cases h : 4 * t < 3 * a * a * c
    · exact h
    · have hle : 3 * a * a * c ≤ 4 * t := by omega
      exact (Nat.not_le_of_lt hlarge (Nat.mul_le_mul hle hle)).elim
  have htail : 4 ≤ (3 * a + 1) * c := by
    simpa using Nat.mul_le_mul (by omega : 4 ≤ 3 * a + 1) hc
  have hsplit : (3 * a * a + 3 * a + 1) * c =
      3 * a * a * c + (3 * a + 1) * c := by grind
  rw [hsplit]
  omega

theorem cubic_power_gap (a c gap : Nat) (hc : 1 ≤ c)
    (hgap : 3 * a * a * c ≤ gap) :
    27 * (a * a * a * c) ^ 2 ≤ gap ^ 3 := by
  have hpow := Nat.pow_le_pow_left hgap 3
  have hnorm : (3 * a * a * c) ^ 3 = 27 * (a * a * a * c) ^ 2 * c := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  rw [hnorm] at hpow
  have hm := Nat.mul_le_mul_left (27 * (a * a * a * c) ^ 2) hc
  exact Nat.le_trans (by simpa using hm) hpow

theorem quartic_gap_upper (t z lower : Nat) (hsize : 64 * z ^ 3 ≤ t)
    (hlower : t ^ 2 ≤ 4 * lower) :
    (4 * t * z) ^ 3 ≤ 16 * lower ^ 2 := by
  have hsize' := Nat.mul_le_mul_right (t ^ 3) hsize
  have hnorm : 64 * z ^ 3 * t ^ 3 = (4 * t * z) ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  rw [hnorm] at hsize'
  have hright : t * t ^ 3 = (t ^ 2) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  rw [hright] at hsize'
  have hpow := Nat.pow_le_pow_left hlower 2
  rw [Nat.mul_pow] at hpow
  exact Nat.le_trans hsize' (by simpa using hpow)

theorem strictly_between_squares (a h : Nat) (hh : 0 < h) (ha : h ≤ a) :
    a * a < a * a + 2 * h ∧ a * a + 2 * h < (a + 1) * (a + 1) := by
  have hnext : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by grind
  rw [hnext]
  omega

theorem exclude_normalized_pair (a b k t : Nat) (ha : 2 ≤ a) (hab : a + 1 ≤ b)
    (hsize : t * t < a ^ (k + 3))
    (hclose : b ^ (k + 3) ≤ a ^ (k + 3) + 4 * (t + 1)) : False := by
  have hc : 1 ≤ a ^ k := by
    simpa using Nat.pow_le_pow_left (by omega : 1 ≤ a) k
  have hnorm : a ^ (k + 3) = a * a * a * a ^ k := by
    rw [Nat.pow_add a k 3]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  have hsize' : t * t < a * a * a * a ^ k := hnorm ▸ hsize
  have hlarge := normalized_gap a (a ^ k) t ha hc hsize'
  have hgap := power_gap a b k hab
  omega

theorem even_quartic_identity (d u z : Int) :
    (2 * d * u) ^ 4 + 4 * (d * z) ^ 4 =
      4 * d ^ 4 * (2 * u * u - 2 * u * z + z * z) *
        (2 * u * u + 2 * u * z + z * z) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  grind

theorem exclude_large_pair (a b k t z : Nat) (ha : 2 ≤ a) (hab : a + 1 ≤ b)
    (hsize : 64 * z ^ 3 ≤ t) (hlower : t ^ 2 ≤ 4 * a ^ (k + 3))
    (hclose : b ^ (k + 3) ≤ a ^ (k + 3) + 4 * t * z) : False := by
  have hc : 1 ≤ a ^ k := by
    simpa using Nat.pow_le_pow_left (by omega : 1 ≤ a) k
  have hnorm : a * a * a * a ^ k = a ^ (k + 3) := by
    rw [Nat.pow_add a k 3]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  have hstep := power_gap a b k hab
  have hsplit : (3 * a * a + 3 * a + 1) * a ^ k =
      3 * a * a * a ^ k + (3 * a + 1) * a ^ k := by grind
  rw [hsplit] at hstep
  have hgap : 3 * a * a * a ^ k ≤ 4 * t * z := by omega
  have hbig := cubic_power_gap a (a ^ k) (4 * t * z) hc hgap
  rw [hnorm] at hbig
  have hsmall := quartic_gap_upper t z (a ^ (k + 3)) hsize hlower
  have hpos : 0 < (a ^ (k + 3)) ^ 2 := Nat.pow_pos (Nat.pow_pos (by omega))
  omega

theorem odd_lower_factor_bound (s w : Nat) (h : 2 * w ≤ s) :
    s ^ 2 ≤ 4 * ((s - w) ^ 2 + w ^ 2) := by
  have hstep : s ≤ 2 * (s - w) := by omega
  have hpow := Nat.pow_le_pow_left hstep 2
  rw [Nat.mul_pow] at hpow
  change s ^ 2 ≤ 4 * (s - w) ^ 2 at hpow
  omega

end A232616
