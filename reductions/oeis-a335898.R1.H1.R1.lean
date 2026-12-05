import OMAReductions.R_oeis_a335898_R1

/-!
# Odd residues and doubling for A335898

The nonzero residues modulo sixteen are certified directly from the
recurrence. For larger residues, odd residues are the first case. Every
even residue below the next power of two is twice a positive residue
below the previous power of two, which gives the second case.
-/


namespace OMA.R_oeis_a335898_R1_H1_R1

open OMA.S_oeis_a335898

/-- Values a(0) through a(1314), checked in blocks by the recurrence below. -/
-- Each 32-bit word stores eight consecutive values in four-bit digits,
-- with the earliest value in the least significant digit.
private def trace (i : ℕ) : ℕ :=
  let word := (#[0x32222110, 0x44334323, 0x44444444, 0x45544444, 0x65565455, 0x66666655, 0x56666666, 0x66566466,
    0x78667666, 0x66666666, 0x67766666, 0x77677677, 0x87787776, 0x77877877, 0x88888888, 0x88888888,
    0x88888888, 0x88888888, 0x88888888, 0x88888888, 0x88888888, 0x88888888, 0x88888888, 0x88888888,
    0x88888888, 0x88888888, 0x88888888, 0x88888888, 0x88888888, 0x98998998, 0x89989989, 0x88888899,
    0xa9998998, 0x99a99a99, 0x9a99a99a, 0x98998998, 0xaaaaaa99, 0xaaaaaaaa, 0x9aaaaaaa, 0xa8aa8aa8,
    0xaaaaaa9a, 0xaaaaaaaa, 0xa99aaaaa, 0x99a99a99, 0xaaaaaabb, 0xbabbabba, 0xaaaabbab, 0xaaaaaaaa,
    0xbaaaaaaa, 0xbcbabbab, 0xcbbcbbcb, 0xaaaaaaab, 0xabbaaaaa, 0xcbabbabb, 0xccccccbb, 0xbabccccc,
    0xabbabbab, 0xcbabbabb, 0xcccbbcbb, 0xcccccccc, 0xbcbbcbbc, 0xcbbcbbcb, 0xbbcbbcbb, 0xcccccccc,
    0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc,
    0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc,
    0xcccccccc, 0xcccccccc, 0xcbbccccc, 0xbbcbbcbb, 0xccccdcab, 0xcccccccc, 0xcccccccc, 0x8ccacaac,
    0xcecaceea, 0xcccccccc, 0xcccccccc, 0xcbbccccc, 0xccbcddbb, 0xccccddba, 0xcccccccc, 0xcccccccc,
    0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xccdccccc, 0xddcddcde, 0xcccccccc, 0xcccccccc,
    0xcccccccc, 0xeceeceec, 0xcddceece, 0xddcddcdd, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc,
    0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc,
    0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcddccccc,
    0xddcddcdd, 0xdcddcddc, 0xccccddcd, 0xcccccccc, 0xdcddcddc, 0xcddcddcd, 0xddcddcdd, 0xcccccccc,
    0xcddccccc, 0xddcddcdd, 0xddeddedc, 0xdeddedde, 0xeddedded, 0xcddcdedd, 0xddcddcdd, 0xddeddedc,
    0xdeddedde, 0xeddedded, 0xcddcdedd, 0xddcddcdd, 0xeddedded, 0xeeeeeeee, 0xeeeeeeee, 0xeeeeeeee,
    0xdddcdeee, 0xdeddedde, 0xeeeeeeed, 0xeeeeeeee, 0xeeeeeeee, 0xeddeeeee, 0xddeddedd, 0xeeeeedde,
    0xeeeeeeee, 0xeeeeeeee, 0xdeeeeeee, 0xecefdcee, 0x00000ece] : Array ℕ)[i / 8]!
  word / 16 ^ (i % 8) % 16

private def stepCheck (j : ℕ) : Bool :=
  decide (trace (j + 3) =
    trace ((j + 2) / trace (j + 2)) + trace ((j + 1) / trace (j + 1)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk0 : ∀ r : Fin 32, stepCheck (32 * 0 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk1 : ∀ r : Fin 32, stepCheck (32 * 1 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk2 : ∀ r : Fin 32, stepCheck (32 * 2 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk3 : ∀ r : Fin 32, stepCheck (32 * 3 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk4 : ∀ r : Fin 32, stepCheck (32 * 4 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk5 : ∀ r : Fin 32, stepCheck (32 * 5 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk6 : ∀ r : Fin 32, stepCheck (32 * 6 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk7 : ∀ r : Fin 32, stepCheck (32 * 7 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk8 : ∀ r : Fin 32, stepCheck (32 * 8 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk9 : ∀ r : Fin 32, stepCheck (32 * 9 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk10 : ∀ r : Fin 32, stepCheck (32 * 10 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk11 : ∀ r : Fin 32, stepCheck (32 * 11 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk12 : ∀ r : Fin 32, stepCheck (32 * 12 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk13 : ∀ r : Fin 32, stepCheck (32 * 13 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk14 : ∀ r : Fin 32, stepCheck (32 * 14 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk15 : ∀ r : Fin 32, stepCheck (32 * 15 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk16 : ∀ r : Fin 32, stepCheck (32 * 16 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk17 : ∀ r : Fin 32, stepCheck (32 * 17 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk18 : ∀ r : Fin 32, stepCheck (32 * 18 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk19 : ∀ r : Fin 32, stepCheck (32 * 19 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk20 : ∀ r : Fin 32, stepCheck (32 * 20 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk21 : ∀ r : Fin 32, stepCheck (32 * 21 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk22 : ∀ r : Fin 32, stepCheck (32 * 22 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk23 : ∀ r : Fin 32, stepCheck (32 * 23 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk24 : ∀ r : Fin 32, stepCheck (32 * 24 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk25 : ∀ r : Fin 32, stepCheck (32 * 25 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk26 : ∀ r : Fin 32, stepCheck (32 * 26 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk27 : ∀ r : Fin 32, stepCheck (32 * 27 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk28 : ∀ r : Fin 32, stepCheck (32 * 28 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk29 : ∀ r : Fin 32, stepCheck (32 * 29 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk30 : ∀ r : Fin 32, stepCheck (32 * 30 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk31 : ∀ r : Fin 32, stepCheck (32 * 31 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk32 : ∀ r : Fin 32, stepCheck (32 * 32 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk33 : ∀ r : Fin 32, stepCheck (32 * 33 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk34 : ∀ r : Fin 32, stepCheck (32 * 34 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk35 : ∀ r : Fin 32, stepCheck (32 * 35 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk36 : ∀ r : Fin 32, stepCheck (32 * 36 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk37 : ∀ r : Fin 32, stepCheck (32 * 37 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk38 : ∀ r : Fin 32, stepCheck (32 * 38 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk39 : ∀ r : Fin 32, stepCheck (32 * 39 + r.val) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem chunk40 : ∀ r : Fin 32, stepCheck (32 * 40 + r.val) = true := by decide

private lemma trace_step (j : ℕ) (h : j < 1312) :
    trace (j + 3) = trace ((j + 2) / trace (j + 2)) + trace ((j + 1) / trace (j + 1)) := by
  have hb : stepCheck j = true := by
    let q := j / 32
    let r : Fin 32 := ⟨j % 32, Nat.mod_lt _ (by decide)⟩
    have hj : j = 32 * q + r.val := by dsimp [q, r]; omega
    have hq : q < 41 := by dsimp [q]; omega
    rw [hj]
    interval_cases q
    exacts [chunk0 r, chunk1 r, chunk2 r, chunk3 r, chunk4 r, chunk5 r, chunk6 r, chunk7 r,
      chunk8 r, chunk9 r, chunk10 r, chunk11 r, chunk12 r, chunk13 r, chunk14 r, chunk15 r,
      chunk16 r, chunk17 r, chunk18 r, chunk19 r, chunk20 r, chunk21 r, chunk22 r, chunk23 r,
      chunk24 r, chunk25 r, chunk26 r, chunk27 r, chunk28 r, chunk29 r, chunk30 r, chunk31 r,
      chunk32 r, chunk33 r, chunk34 r, chunk35 r, chunk36 r, chunk37 r, chunk38 r, chunk39 r,
      chunk40 r]
  exact of_decide_eq_true hb

set_option maxRecDepth 12000 in
private theorem trace_eq (n : ℕ) (hn : n ≤ 1314) : trace n = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 3
    · interval_cases n <;> decide
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
    rw [BookerAlkan.recurrence]
    have hs := trace_step j (by omega)
    rw [ih (j + 2) (by omega) (by omega), ih (j + 1) (by omega) (by omega)] at hs
    rw [ih ((j + 2) / a (j + 2)) (by have := Nat.div_le_self (j + 2) (a (j + 2)); omega)
          (by have := Nat.div_le_self (j + 2) (a (j + 2)); omega),
        ih ((j + 1) / a (j + 1)) (by have := Nat.div_le_self (j + 1) (a (j + 1)); omega)
          (by have := Nat.div_le_self (j + 1) (a (j + 1)); omega)] at hs
    exact hs

set_option maxRecDepth 12000 in
theorem values_through_fifteen (v : ℕ) (hv : 0 < v) (h : v ≤ 15) : ∃ n, 0 < n ∧ a n = v := by
  by_cases hs : v ≤ 8
  · exact BookerAlkan.small_values hv hs
  have hl : 9 ≤ v := by omega
  interval_cases v
  · exact ⟨233, by decide, (trace_eq 233 (by decide)).symm.trans (by decide)⟩
  · exact ⟨263, by decide, (trace_eq 263 (by decide)).symm.trans (by decide)⟩
  · exact ⟨352, by decide, (trace_eq 352 (by decide)).symm.trans (by decide)⟩
  · exact ⟨398, by decide, (trace_eq 398 (by decide)).symm.trans (by decide)⟩
  · exact ⟨675, by decide, (trace_eq 675 (by decide)).symm.trans (by decide)⟩
  · exact ⟨705, by decide, (trace_eq 705 (by decide)).symm.trans (by decide)⟩
  · exact ⟨1308, by decide, (trace_eq 1308 (by decide)).symm.trans (by decide)⟩

/-- Every odd residue beyond the certified initial range occurs. -/
def H1 : Prop :=
  ∀ k r : ℕ, 15 < r → r % 2 = 1 → r < 2 ^ k →
    ∃ n : ℕ, 0 < n ∧ a n % 2 ^ k = r

/-- A represented positive residue lifts under doubling to the next modulus. -/
def H2 : Prop :=
  ∀ k r : ℕ, 0 < r → 15 < 2 * r → r < 2 ^ k →
    (∃ n : ℕ, 0 < n ∧ a n % 2 ^ k = r) →
    ∃ n : ℕ, 0 < n ∧ a n % 2 ^ (k + 1) = 2 * r

theorem main : H1 → H2 → OMA.R_oeis_a335898_R1.H1 := by
  intro hOdd hDouble k
  induction k with
  | zero =>
    intro r hpos hlt
    norm_num at hlt
    omega
  | succ k ih =>
    intro r hpos hlt
    by_cases hsmall : r ≤ 15
    · obtain ⟨n, hn, he⟩ := values_through_fifteen r hpos hsmall
      exact ⟨n, hn, by rw [he, Nat.mod_eq_of_lt hlt]⟩
    by_cases hodd : r % 2 = 1
    · exact hOdd (k + 1) r (by omega) hodd hlt
    have he : r = 2 * (r / 2) := by omega
    have hq : 0 < r / 2 := by omega
    have hpow : r / 2 < 2 ^ k := by rw [pow_succ] at hlt; omega
    rcases hDouble k (r / 2) hq (by omega) hpow (ih (r / 2) hq hpow) with ⟨n, hn, heq⟩
    exact ⟨n, hn, heq.trans he.symm⟩

end OMA.R_oeis_a335898_R1_H1_R1
