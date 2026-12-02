import Lean

set_option autoImplicit false

namespace A055487

/-- A competitor with at least three prime factors has a large totient gap.
    The hypotheses come from its smallest prime and all multiples of that prime. -/
theorem cubic_gap (n m r gap : Nat) (hnm : n < m)
    (hr : r * r * r ≤ m) (hgap : m ≤ r * gap) :
    n * n < gap * gap * gap := by
  have hm : 0 < m := by omega
  have hm3 := Nat.mul_le_mul (Nat.mul_le_mul hgap hgap) hgap
  have hsplit : (r * gap) * (r * gap) * (r * gap) =
      (r * r * r) * (gap * gap * gap) := by grind
  rw [hsplit] at hm3
  have hscaled : m * (m * m) ≤ m * (gap * gap * gap) := by
    rw [← Nat.mul_assoc m m m]
    exact Nat.le_trans hm3 (Nat.mul_le_mul_right (gap * gap * gap) hr)
  have hbound := Nat.le_of_mul_le_mul_left hscaled hm
  have hsquare : n * n < m * m :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.le_of_lt hnm))
      (Nat.mul_lt_mul_of_pos_left hnm hm)
  exact Nat.lt_of_lt_of_le hsquare hbound

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def modPowLoop (modulus : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, exponent, acc =>
    if exponent = 0 then acc
    else
      let nextAcc := if exponent % 2 = 0 then acc else (acc * base) % modulus
      modPowLoop modulus fuel (base * base % modulus) (exponent / 2) nextAcc

def modPow (modulus base exponent : Nat) : Nat :=
  modPowLoop modulus (exponent.log2 + 1) base exponent 1

def primeByTrial (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || n % d != 0)

def certificateConditions (m known : Nat) (factors : List (Nat × Nat × Nat)) : Bool :=
  decide (m < known * known) && ((m - 1) % known == 0) &&
    (factors.foldl (fun z (p, e, _) => z * p ^ e) 1 == known) &&
    decide ((factors.map (fun (p, _, _) => p)).Nodup) &&
    factors.all (fun (p, e, a) =>
      primeByTrial p && ((m - 1) / p ^ e % p != 0) &&
        modPow m a (m - 1) == 1 &&
        (modPow m a ((m - 1) / p) + m - 1).gcd m == 1)

def p251 : Nat :=
  148949209580261050154252531494664256271978243125633463747135451541277726755777083201903214448295431127559955316382747871527384588749880264969883689722432667461199069777798872038795382694606211318644394752000000001

def q251 : Nat :=
  5447809516914147355341713423990587044686320558069707051857919651915634346860511482513703690543159565108327113286311044660698384994410112348775090114032606188045969548273386171672088043915340117777843870178444713044957492616259174400000000000000000000000000000000000000000000000000001

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem first_pair_arithmetic :
    (p251 - 1) * (q251 - 1) = factorial 251 ∧
      (p251 + q251 - 1)^3 ≤ (factorial 251)^2 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem first_pair_certificate_checks :
    certificateConditions p251
      6992607016992471947215189224664433439947058241119342102410171149048636167508101198051749666597427528217995565797
      [(3, 119, 3), (7, 8, 2), (13, 9, 2), (17, 8, 2), (31, 5, 2), (37, 5, 2), (41, 4, 2), (47, 4, 2)] = true ∧
    certificateConditions q251
      215275992156941046128738603738246458293868495444744838354117022054948280346641983995930781025479059046400000000000000000000000000000000000000000000000000000
      [(2, 227, 127), (5, 53, 2), (7, 32, 2), (11, 22, 2)] = true := by
  decide +kernel

/-- A two-sided balance bound implies the short-pair cube inequality. -/
theorem balanced_implies_short (x y : Nat) (hsize : 13824 ≤ x * y)
    (hx : x * x ≤ 2 * (x * y)) (hy : y * y ≤ 2 * (x * y)) :
    (x + y + 1) ^ 3 ≤ (x * y) ^ 2 := by
  have hxpos : 0 < x := by
    by_cases h : 0 < x
    · exact h
    · have hx0 : x = 0 := by omega
      simp [hx0] at hsize
  have hsum : (x + y) * (x + y) ≤ 6 * (x * y) := by
    have hsplit : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
      grind
    rw [hsplit]
    omega
  have hgap : x + y + 1 ≤ 2 * (x + y) := by omega
  have hgap2 := Nat.mul_le_mul hgap hgap
  have hscaled : (2 * (x + y)) * (2 * (x + y)) = 4 * ((x + y) * (x + y)) := by
    grind
  rw [hscaled] at hgap2
  have hsquare : (x + y + 1) ^ 2 ≤ 24 * (x * y) := by
    rw [Nat.pow_succ, Nat.pow_one]
    omega
  have hcubes := Nat.pow_le_pow_left hsquare 3
  have hlimit : (24 * (x * y)) ^ 3 ≤ ((x * y) ^ 2) ^ 2 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    change 13824 * (x * y) ^ 3 ≤ (x * y) ^ 4
    rw [Nat.pow_succ (x * y) 3, Nat.mul_comm ((x * y) ^ 3) (x * y)]
    exact Nat.mul_le_mul_right ((x * y) ^ 3) hsize
  have hpow : ((x + y + 1) ^ 3) ^ 2 ≤ ((x * y) ^ 2) ^ 2 := by
    have heq : ((x + y + 1) ^ 3) ^ 2 = ((x + y + 1) ^ 2) ^ 3 := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
    rw [heq]
    exact Nat.le_trans hcubes hlimit
  by_cases h : (x + y + 1) ^ 3 ≤ (x * y) ^ 2
  · exact h
  · have hstrict : (x * y) ^ 2 < (x + y + 1) ^ 3 := by omega
    have hrev := Nat.pow_lt_pow_left hstrict (by decide : (2 : Nat) ≠ 0)
    omega

end A055487
