import Lean

-- Recompute the exact modular search from oeis-a023887.md.
def powModLoop (modulus : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let nextAcc := if exp % 2 == 1 then (acc * base) % modulus else acc
      powModLoop modulus fuel ((base * base) % modulus) (exp / 2) nextAcc

def powMod (base exp modulus : Nat) : Nat :=
  powModLoop modulus (exp.log2 + 1) (base % modulus) exp (1 % modulus)

def main : IO Unit := do
  let p := 23
  let exp := p ^ (p - 1)
  let limit := 12000000
  let stride := 4 * p ^ p
  let wheel : Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
    137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199].foldl (· * ·) 1
  for k in [1:(limit + 1)] do
    let q := stride * k + 1
    if q.gcd wheel == 1 then
      let r := powMod p exp q
      if r != 1 && powMod r p q == 1 then
        let sum := (List.range p).foldl (fun acc i => (acc + powMod r i q) % q) 0
        if sum == 0 then
          throw <| IO.userError s!"Divisor found at k={k}: {q}"
  IO.println s!"No qualifying divisor through {stride * limit + 1}"
