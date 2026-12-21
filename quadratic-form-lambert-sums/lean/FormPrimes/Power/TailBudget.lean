module

public import FormPrimes.Power.Pool

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular
open Real

theorem scale_sum (H : ℕ) : ∑ i ∈ Icc 1 H, 1/((i:ℝ)*(i+1)) ≤ 1 := by
  rw [← Ico_add_one_right_eq_Icc]
  refine le_trans (sum_le_sum (g:=fun i : ℕ => -(1/((i+1:ℕ):ℝ))- -(1/(i:ℝ))) ?_) ?_
  · intro i hi
    have hi' : 0 < i := (mem_Ico.mp hi).1
    push_cast
    exact le_of_eq (by field_simp;ring)
  rw [sum_Ico_sub (fun i : ℕ => -(1/(i:ℝ))) (by omega)]
  push_cast
  linarith [show 0 ≤ 1/((H:ℝ)+1) by positivity]

namespace Screening

variable {κ ι : Type} {D Q W r J i : ℕ} {T : Finset ι} {y : ι → ℕ} {B F C : ℝ}
  {R : Screening κ D} {x : κ} {P : κ → ℕ → Prop}

structure TailData (R : Screening κ D) (T : Finset ι) (y : ι → ℕ)
    (Q W J r : ℕ) (P : κ → ℕ → Prop) (B C : ℝ) : Prop where
  lift : Law.LiftBound D C
  wide : exp 18 ≤ room J
  fits : (R.L:ℝ) ≤ room J
  small : B ≤ room J
  fixed : C ≤ room J
  tol : Tolerates D r J
  starts : ∀ x ∈ R.keys, ∀ i ∈ Icc 1 R.H, P x i → J < i
  unit : ∀ x ∈ R.keys, ∀ i ∈ Icc 1 R.H, P x i → ∀ v ∈ T,
    (y v).Coprime (R.row x i).constant.natAbs
  coprime : ∀ x ∈ R.keys, ∀ i ∈ Icc 1 R.H, P x i → ∀ v ∈ T,
    ((R.row x i).value (y v)).natAbs.Coprime Q
  content : ∀ x ∈ R.keys, ∀ i ∈ Icc 1 R.H, P x i →
    ((R.row x i).content.divisors.card:ℝ) ≤ room J
  size : ∀ x ∈ R.keys, ∀ i ∈ Icc 1 R.H, P x i → ∀ v ∈ T,
    (R.row x i).value (y v) ≠ 0 ∧ ((R.row x i).value (y v)).natAbs ≤ W^r

def lost (R : Screening κ D) (T : Finset ι) (y : ι → ℕ)
    (P : κ → ℕ → Prop) (x : κ) (i : ℕ) :=
  (R.pool T y).filter fun v => P x i ∧
    (5/4:ℝ)^i < (((R.row x i).value (y v)).natAbs.divisors.card:ℝ)

variable (u : Law T y Q F B) (h : R.Conditions T y Q W F B)
    (G : R.TailData T y Q W J r P B C)
include u h G

theorem lost_at (hx : x ∈ R.keys) (hi : i ∈ Icc 1 R.H) :
    ((R.lost T y P x i).card:ℝ) ≤
      ((R.pool T y).card:ℝ)/(4*R.L) * (1/((i:ℝ)*(i+1))) := by
  have hl := R.large
  have hi' : 0 < i := (mem_Icc.mp hi).1
  by_cases hp : P x i
  · have hj := G.starts x hx i hi hp
    have ho := room_mono hj.le
    have hg := G.wide.trans ho
    have ht := mean u h G.lift hx hi (G.unit x hx i hi hp) (G.coprime x hx i hi hp)
    have hc := charge D hg (G.fits.trans ho) h.pos.le (G.small.trans ho)
      (zero_le_one.trans G.lift.1) (G.fixed.trans ho)
    have hm : ((R.lost T y P x i).card:ℝ)*limitCount D i ≤
        4*C*factorCost D (R.cutoff i)*B*(R.pool T y).card := by
      rw [← nsmul_eq_mul,← sum_const]
      have hsub : R.lost T y P x i ⊆ R.pool T y := filter_subset ..
      refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => by positivity)).trans ht)
      refine sum_le_sum fun v hv => le_of_not_ge ?_
      obtain ⟨hv',_,hh⟩ := mem_filter.mp hv
      have hv₀ := (mem_filter.mp hv').1
      have hs := G.size x hx i hi hp v hv₀
      intro he
      exact hh.not_ge (tally_limit _ G.tol hj h.width hs.1 hs.2
        ((G.content x hx i hi hp).trans ho) (by linarith [add_one_le_exp 18]) he)
    have he : 0 < limitCount D i := by unfold limitCount room;positivity
    apply (mul_le_mul_iff_left₀ he).mp
    refine hm.trans ?_
    have h1 : 0 < (R.L:ℝ) := by exact_mod_cast hl
    calc
      _ = 4*C*factorCost D ((R.L*i)^2)*B * (4*R.L*i*(i+1:ℝ)) *
          (((R.pool T y).card:ℝ)/(4*R.L)*(1/((i:ℝ)*(i+1)))) := by
        unfold cutoff;field_simp
      _ ≤ _ := by rw [mul_comm _ (limitCount D i)]; gcongr
  have he : R.lost T y P x i = ∅ := by simp [lost,hp]
  rw [he,card_empty,Nat.cast_zero]
  positivity

end Screening
end Modular

end PowerClasses
