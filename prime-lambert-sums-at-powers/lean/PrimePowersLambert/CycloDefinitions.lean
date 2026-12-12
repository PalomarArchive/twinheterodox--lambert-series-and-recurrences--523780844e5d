module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public import PrimePowersLambert.Definitions

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset
open scoped Classical

open Polynomial

def cofactor (d m : ℕ) : ℤ[X] := ∏ j ∈ d.divisors.erase m, cyclotomic j ℤ

def cycValue (b m : ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑' p, (primePart a p:ℝ) / (cyclotomic m ℝ).eval ((b:ℝ)^p)

end PrimePowersLambert
