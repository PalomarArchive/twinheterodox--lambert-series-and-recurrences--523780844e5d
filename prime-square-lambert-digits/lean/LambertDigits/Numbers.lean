module

public import LambertDigits.Score

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

def shift (d i : ℕ) := 2^(14+i)/(2^d-1)

def amount (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => amount r j + radix ^ r j

def initial (u : Bool) :=
  fold (amount (shift 9) 9 * fold (amount (shift 4) 4 * start u))

def tick (a : ℕ) := fold (amount (fun i => 2^i) 14 * a)

def readTop (a : ℕ) := a >>> 1048512

def numbers (u : Bool) : List ℕ :=
  if u then
    [393229, 5144794, 67735012, 898981384, 12041922128, 162874045088,
      2223925998656, 30628102239360]
  else
    [786419, 11370278, 163475996, 2334827000, 33151703472, 468475006304,
      6594671168448, 92562062019456]

def checkList : List ℕ → ℕ → Bool
  | [], _ => true
  | n :: ns, a =>
    (a < cycleSize radix width) && (readTop a == n) && checkList ns (tick a)

set_option maxHeartbeats 4000000 in
theorem validated (u : Bool) : checkList (numbers u) (initial u) = true := by
  cases u <;> decide +kernel

end Digits
end LambertDigits
