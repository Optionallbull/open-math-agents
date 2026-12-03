import Std

namespace OeisA265099Witnesses

set_option maxRecDepth 10000

def stoppingCounts (fuel x : Nat) : Option (Nat × Nat) :=
  if x = 1 then some (0, 0)
  else
    match fuel with
    | 0 => none
    | fuel + 1 =>
        if x % 2 = 0 then
          (stoppingCounts fuel (x / 2)).map fun (h, t) => (h + 1, t)
        else
          (stoppingCounts fuel (3 * x + 1)).map fun (h, t) => (h, t + 1)

def isWitness (n x fuel : Nat) : Bool :=
  match stoppingCounts fuel x with
  | some (h, t) => decide (0 < x ∧ 2 ^ h / 3 ^ t = x + n)
  | none => false

example : isWitness 0 1 0 = true := by decide
example : isWitness 1 909 15 = true := by decide
example : isWitness 2 29125 20 = true := by decide
example : isWitness 3 233013 23 = true := by decide
example : isWitness 4 17274317267012876863 82 = true := by decide
example : isWitness 5 77667 24 = true := by decide
example : isWitness 6 25911475900519315295 80 = true := by decide
example : isWitness 7 116501 22 = true := by decide
example : isWitness 9 38867213850778972943 78 = true := by decide
example : isWitness 10 2545165795 39 = true := by decide

end OeisA265099Witnesses
