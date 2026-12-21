module

public import FormPrimes.Power.Frame

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Frame
variable {S T : Finset ℕ} {A : Frame S} {B : Frame T} {R V : ℝ}
  {f g : ℕ → ℝ} {x y : A.I → ℂ} {z : B.I → ℂ}

def kernel (a : Tone) (n : ℕ) := a.atNat n / (Real.sqrt (a.level:ℝ):ℂ)

structure Shows (A : Frame S) (f : ℕ → ℝ) (x : A.I → ℂ) (R : ℝ) : Prop where
  eval : ∀ n : ℕ, n.Coprime (packet S) → (f n:ℂ) = ∑ i, x i * kernel (A.tone i) n
  cap : ∀ i, x i ≠ 0 → ((A.tone i).level:ℝ) ≤ R

def spike (A : Frame S) (i : A.I) : ℂ := if i = A.main then 1 else 0

theorem const (A : Frame S) (hr : 1 ≤ R) : A.Shows 1 A.spike R := by
  constructor
  · intro n _
    simp [spike,ite_mul,kernel,A.principal,A.unit]
  · intro i hi
    have : i = A.main := by by_contra h; simp [spike,h] at hi
    simpa [this,A.principal]

theorem zero (A : Frame S) (R : ℝ) : A.Shows 0 0 R := by
  constructor <;> simp

theorem Shows.relax (H : A.Shows f x R) (hr : R ≤ V) : A.Shows f x V :=
  ⟨H.eval,fun i hi => (H.cap i hi).trans hr⟩

theorem Shows.sub (H : A.Shows f x R) (G : A.Shows g y R) :
    A.Shows (f-g) (x-y) R := by
  constructor
  · intro n hn
    simp only [Pi.sub_apply,Complex.ofReal_sub,H.eval n hn,G.eval n hn,sub_mul,sum_sub_distrib]
  · intro i hi
    by_cases he : x i = 0
    · exact G.cap i fun hh => hi (by simp [he,hh])
    exact H.cap i he

def cross {ι κ : Type} (x : ι → ℂ) (y : κ → ℂ) (i : ι × κ) := x i.1 * y i.2

theorem kernel_join (a b : Tone) (h : a.level.Coprime b.level) (n : ℕ) :
    kernel (a.join b h) n = kernel a n * kernel b n := by
  change (Tone.tensor a.χ b.χ) n / (Real.sqrt ((a.level*b.level:ℕ):ℝ):ℂ) =
    kernel a n * kernel b n
  rw [Tone.tensor,Tone.apply_pair,Nat.cast_mul,Real.sqrt_mul (by positivity),Complex.ofReal_mul,
    kernel,kernel,div_mul_div_comm]
  rfl

theorem Shows.mul (H : A.Shows f x R) (G : B.Shows g z V) (h : Disjoint S T)
    (d : (packet S).Coprime (packet T)) :
    (A.pair B h d).Shows (f*g) (cross x z) (R*V) := by
  constructor
  · intro n hn
    rw [combine h,Nat.coprime_mul_iff_right] at hn
    rw [Pi.mul_apply,Complex.ofReal_mul,H.eval n hn.1,G.eval n hn.2]
    change _ = ∑ i : A.I × B.I, x i.1 * z i.2 *
      kernel ((A.tone i.1).join (B.tone i.2)
        ((d.of_dvd_left (A.divides _)).of_dvd_right (B.divides _))) n
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [kernel_join]; ring
  · rintro ⟨i,j⟩ hij
    have hi := H.cap i fun e => hij (by simp [cross,e])
    have hj := G.cap j fun e => hij (by simp [cross,e])
    change (((A.tone i).level*(B.tone j).level:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul hi hj (by positivity) ((Nat.cast_nonneg _).trans hi)

end Modular.Frame

end PowerClasses
