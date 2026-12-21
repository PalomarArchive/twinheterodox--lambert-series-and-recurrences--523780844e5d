module

public import FormPrimes.Power.Shells

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Real

theorem low_square {Z : ℝ} (hz : 1 < Z) : 1 ≤ lowLimit Z ∧ lowLimit Z ^ 2 ≤ Z := by
  have ht := log_pos hz
  refine ⟨one_le_exp_iff.mpr (by linarith),?_⟩
  rw [lowLimit,sq,← exp_add,← log_le_log_iff (exp_pos _) (zero_lt_one.trans hz),log_exp]
  linarith

theorem low_scale {Z : ℝ} (hz : 1 < Z) (n : ℕ) :
    lowLimit Z ^ (n+1) ≤ max (lowLimit Z) (Z^n) := by
  have ⟨hl,hs⟩ := low_square hz
  by_cases h : n = 0
  · simp [h]
  refine le_max_of_le_right ?_
  exact le_trans (pow_le_pow_right₀ hl (show n+1 ≤ 2*n by omega)) (by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hs _)

namespace Smooth

variable {P : Finset ℕ} {k M Q : ℕ} [NeZero Q] {Z ρ η C B : ℝ} {I : Finset Tone}
  (u : Smooth P Q Z ρ η k M) (H : LargeSieve C) (hc : 1 ≤ C)
  (hcost : 2*C*(2*Z*(4*M)/P.card)^4 ≤ fourth Z / 2)

include u H hc hcost

theorem summed (hw : 2 ≤ fourth Z)
    (hsmall : ∀ A : Finset Tone, (∀ x ∈ A, x.level.Coprime Q ∧ (x.level:ℝ) ≤ lowLimit Z) →
      ∑ x ∈ A, envelope P Q k η x ≤ B)
    (hI : ∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ Z^M) :
    ∑ x ∈ I, envelope P Q k η x / (x.level:ℝ)^(1/4:ℝ) ≤ B + 24 := by
  let a (x : Tone) := envelope P Q k η x / (x.level:ℝ)^(1/4:ℝ)
  have hz := u.hz
  have hl := (low_square hz).1
  have hc' (n : ℕ) (hn : n ≤ M) (A : Finset Tone)
      (ha : ∀ x ∈ A, x.level.Coprime Q ∧ (x.level:ℝ) ≤ max (lowLimit Z) (Z^n)) :
      ∑ x ∈ A, a x ≤ B + 12 * ∑ i ∈ range (n+1), (1/2:ℝ)^i := by
    induction n generalizing A with
    | zero =>
      simp only [pow_zero,max_eq_left hl] at ha
      have hb := hsmall A ha
      refine le_trans (sum_le_sum (g:=envelope P Q k η) fun x _ => ?_) (hb.trans ?_)
      · exact div_le_self (envelope_nn _ _ _ u.eta _) (one_le_rpow
          (by exact_mod_cast x.pos : (1:ℝ) ≤ x.level) (by norm_num))
      norm_num
    | succ n ih =>
      let T (x : Tone) := (x.level:ℝ) ≤ max (lowLimit Z) (Z^n)
      have hj := ih (by omega) (A.filter T)
        (fun x h => ⟨(ha x (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      have hh (x) (h : x ∈ A.filter fun x => ¬ T x) : x.level.Coprime Q ∧
          (x.level:ℝ) ≤ Z^(n+1) ∧ lowLimit Z ^ (n+1) ≤ (x.level:ℝ) := by
        obtain ⟨hx,ht⟩ := mem_filter.mp h
        have hlt := lt_of_not_ge ht
        refine ⟨(ha x hx).1,?_,(low_scale hz n).trans hlt.le⟩
        exact (le_max_iff.mp (ha x hx).2).resolve_left
          (not_le.mpr (lt_of_le_of_lt (le_max_left ..) hlt))
      have hb := u.band H hc hcost (mem_Icc.mpr ⟨Nat.succ_pos n,hn⟩) hw hh
      rw [← sum_filter_add_sum_filter_not A T,sum_range_succ]
      exact (add_le_add hj hb).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)
  refine (hc' M le_rfl I (fun x h => ⟨(hI x h).1,le_max_of_le_right (hI x h).2⟩)).trans ?_
  linarith [sum_geometric_two_le (M+1)]

end Smooth

end PowerClasses
