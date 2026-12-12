module

public import HigherLucas.Inversion

@[expose] public section
noncomputable section
namespace HigherLucas
open Polynomial


/-- Values of the uncentered denominator at the two embeddings. -/
def den (x f : ℝ) (a : ℕ) (k : ℤ) := (a : ℝ) * x^k * f

def centered (x f : ℝ) (a h : ℕ) := (a:ℝ) * (x^h)⁻¹ * ((x-1)*f)

/-- The two specializations of the denominator lemma use the same
integer polynomial. The factors f and g are evaluated at x and x⁻¹. -/
def Clearing (x f g : ℝ) (a : ℕ) (k : ℤ) (p p' : ℝ) :=
  ∃ P : ℤ[X], den x g a k * p = aeval x⁻¹ P ∧ den x⁻¹ f a k * p' = aeval x P

theorem transport {x y f z p : ℝ} (a h e : ℕ) (k : ℤ)
    (hx : x ≠ 0)
    (hd : den x f a k * p = z) :
    x^h * (a:ℝ) * ((y-1)*f) * (x^e*p) = x^((h:ℤ)-k+e) * (y-1) * z := by
  rw [← hd,zpow_add₀ hx,zpow_sub₀ hx,zpow_natCast,zpow_natCast,den]
  have hn := zpow_ne_zero k hx
  field_simp

theorem center (x : ℝ) (hx : 0 < x) (hl : x < 1) (t : ℕ) (ht : x+x⁻¹=t)
    (n e : ℕ) (hn : Odd n) (p p' : ℝ) (hp : Presented x n e p p')
    (f g : ℝ) (a h : ℕ) (k : ℤ)
    (hg : (x-1)*f = x^(2*h)*((x⁻¹-1)*g)) (hc : Clearing x f g a k p p') :
    ∃ m : ℤ, centered x f a h * (x^e*p) = m := by
  obtain ⟨P,hd,hd'⟩ := hc
  have hx' := hx.ne'
  have he : x * x⁻¹ = 1 := mul_inv_cancel₀ hx'
  have h₁ := transport (y:=x⁻¹) a h e k hx' hd
  have h₂ := transport (y:=x) a h e k (inv_ne_zero hx') hd'
  have ht₁ : centered x f a h = x^h * (a:ℝ) * ((x⁻¹-1)*g) := by
    rw [centered,hg,mul_comm 2 h,pow_mul];field_simp
  have ht₂ : centered x f a h = (x⁻¹)^h * (a:ℝ) * ((x-1)*f) := by
    rw [centered,inv_pow];ring
  rw [← ht₁] at h₁
  rw [← ht₂,← inversion x hx' n e hn p p' hp] at h₂
  have hy : Pair x x⁻¹ (x⁻¹-1) (x-1) :=
    ⟨(t:ℤ)-1,-1,by push_cast;constructor <;>linarith⟩
  have H := Pair.mul ht he (Pair.mul ht he (Pair.unitPow ht he ((h:ℤ)-k+e)) hy)
    (Pair.eval ht he P)
  rw [← h₁,← h₂] at H
  exact H.descend (ne_of_lt (hl.trans (one_lt_inv₀ hx |>.mpr hl)))

end HigherLucas
