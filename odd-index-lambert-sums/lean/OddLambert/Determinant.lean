module

public import LucasB.Main
public import LucasB.BAdic.Content
public import LucasB.Odd.Integrality
public import LucasB.Even.Cap
public import LucasB.Cost.CostNew

@[expose] public section
noncomputable section
namespace OddLambert
open Finset LucasInd

theorem mixed (b : ℕ) (hb : 2 ≤ b) (c h : ℤ) (hne : c ≠ 0 ∨ h ≠ 0) :
    Irrational (XiR 1 1 c h ((b : ℝ)⁻¹)) :=
  LucasB.irrational_mixed_of c h hb (LucasB.BAdic.badicContent c h hb)
    (LucasB.Odd.integralityNew c h (LucasB.Even.even_cap c h)) (LucasB.Cost.costNew hb) hne

end OddLambert
