module

public import LambertDigits.Weights

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

structure Packet where
  size : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ

def emptyPack : Packet := ⟨1,1,0,0,0,0,0,0,0⟩

def onePack (n : ℕ) : Packet := ⟨n*n,n*n-14,1,0,0,0,0,0,0⟩

def cross (a b : Packet) : Packet where
  size := a.size * b.size
  c0 := a.c0*b.c0
  c1 := a.c0*b.c1 + a.c1*b.c0
  c2 := a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0
  c3 := a.c0*b.c3 + a.c1*b.c2 + a.c2*b.c1 + a.c3*b.c0
  c4 := a.c0*b.c4 + a.c1*b.c3 + a.c2*b.c2 + a.c3*b.c1 + a.c4*b.c0
  c5 := a.c0*b.c5 + a.c1*b.c4 + a.c2*b.c3 + a.c3*b.c2 + a.c4*b.c1 + a.c5*b.c0
  c6 := a.c0*b.c6 + a.c1*b.c5 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2 + a.c5*b.c1 + a.c6*b.c0
  c7 := a.c0*b.c7 + a.c1*b.c6 + a.c2*b.c5 + a.c3*b.c4 + a.c4*b.c3 + a.c5*b.c2 + a.c6*b.c1 + a.c7*b.c0

def joinPack (a b : Packet) : Packet :=
  if a.size = 1 then b else if b.size = 1 then a else cross a b

def fact : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fact n

def single (n : ℕ) : Packet :=
  if Nat.gcd n (fact (min 173 (n-1))) = 1 then onePack n else emptyPack

def snapshot : ℕ → ℕ → Packet
  | 0, a => if a ≤ 30000 then single a else emptyPack
  | j+1, a => joinPack (snapshot j a) (snapshot j (a+2^j))

def combined := snapshot 15 5

def weigh (a : Packet) (f : ℕ → ℕ) : ℕ :=
  a.c0 * f 0 +
  a.c1 * f 1 +
  a.c2 * f 2 +
  a.c3 * f 3 +
  a.c4 * f 4 +
  a.c5 * f 5 +
  a.c6 * f 6 +
  a.c7 * f 7

def computed (u : Bool) := weigh combined (fun j => (numbers u).getD j 0)

def vol := 36*combined.size*width

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem checked_counts :
    614949 * vol ≤ 1000000 * computed true ∧
    1384813 * vol ≤ 1000000 * computed false := by decide +kernel

end Digits
end LambertDigits
