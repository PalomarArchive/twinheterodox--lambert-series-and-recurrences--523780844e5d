module

public import HigherLucas.TailsBound

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real

variable {b ε : ℝ} {k m r i s j : ℕ}

theorem component_bound (h : Base b) (hk : 2 ≤ k) (hr : r ≤ m) (hi : i < k)
    (hs : s ≤ 2*m) (hj : j ≤ m) :
    |component b m k r i s j| ≤ 2*exp (entryCap b k (2*m+1) r)*(exp k*tailConstant m) := by
  have hw : |weight b m k r i s| ≤ exp (entryCap b k (2*m+1) r) :=
    entry_bound h hk (by omega) (by omega) _
  have ho : |other b m k r i s| ≤ exp (entryCap b k (2*m+1) r) :=
    entry_bound h hk (by omega) (by omega) _
  have hp := tailConstant_pos m
  obtain ⟨h₁,h₂⟩ := tail_constant hs hj
  rw [component]
  split
  · obtain ⟨hu,hv⟩ := tail_bounds h hi hs
    have hx : 4*exp k*2^(2*m+1) ≤ exp k*tailConstant m := by
      linarith only [mul_le_mul_of_nonneg_left h₁ (exp_pos k).le]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,two_mul,add_mul]
    exact add_le_add (mul_le_mul hw (hu.trans hx) (abs_nonneg _) (exp_pos _).le)
      (mul_le_mul ho (hv.trans hx) (abs_nonneg _) (exp_pos _).le)
  · have hx := (abs_sub _ _).trans (add_le_add hw ho)
    rw [←two_mul] at hx
    have hy := h₂.trans (le_mul_of_one_le_left hp.le (one_le_exp (Nat.cast_nonneg k)))
    rw [mul_div_assoc,abs_mul,abs_mul,abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,mul_one,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul hx hy (by positivity) (by positivity)]

def logTail (m : ℕ) := log (2*(2*m+1:ℝ)*tailConstant m)

lemma sum_components_bound (h : Base b) (hk : 2 ≤ k) (hr : r ≤ m) (hj : j ≤ m) :
    |∑ i ∈ range k, ∑ s ∈ range (2*m+1), component b m k r i s j| ≤
      exp (entryCap b k (2*m+1) r + 2*k + logTail m) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have H := sum_le_sum (s:=range k) fun i hi ↦ (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=range (2*m+1)) fun s hs ↦
      component_bound h hk hr (mem_range.mp hi) (Nat.le_of_lt_succ (mem_range.mp hs)) hj)
  apply H.trans
  have hp := tailConstant_pos m
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [logTail,exp_add,exp_add,exp_log (by positivity),two_mul (k:ℝ),exp_add]
  have he : (k:ℝ) ≤ exp k := by linarith [add_one_le_exp k]
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (le_of_eq (by ring))

open Filter

theorem vector_size (h : Base b) (hr : r ≤ m) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ j ≤ m, |vector b m k r j| ≤ exp ((4*log b*directCost (2*m+1) r+ε)*(k:ℝ)^2) := by
  filter_upwards [eventually_ge_atTop 2, quadratic_margin he
    (log (diff b 1)+(2*m+1:ℝ)*(3/2)*log b + entryRate b (2*m+1) r + 2)
    (log (diff b 1)-(2*m+1:ℝ)*log (1/4)+log (2*m).factorial +
      entryOffset b (2*m+1)+logTail m)] with k hk ht
  intro j hj
  have hc := clearing_bound h k m
  rw [vector,abs_mul,abs_of_pos hc.pos]
  apply (mul_le_mul hc.2 (sum_components_bound h hk hr hj) (abs_nonneg _) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp,entryCap,principalScale,directCost]
  push_cast
  linarith only [ht]

theorem direct_forms (h : Base b) (hr : 0 < r) (hm : r ≤ m) :
    Forms (first (value b) m) (4*log b*directDecay (2*m+1) r)
      (4*log b*directCost (2*m+1) r) := by
  intro ε he
  filter_upwards [vector_size h hm he,form_size h hr hm he] with k hv hs
  choose L hL using fun j : Fin (m+1) ↦ vector_integer h m k r j
  refine ⟨L,fun j ↦ by rw [←hL]; exact hv j (by omega), ?_⟩
  simp only [←hL,vector_sum]
  exact hs

theorem direct_rank (h : Base b) (hr : 0 < r) (hm : r ≤ m)
    (hd : 0 < directDecay (2*m+1) r) :
    1 + directDecay (2*m+1) r / directCost (2*m+1) r ≤ (rho (value b) m : ℝ) := by
  have hw : 0 < 4*log b := by have := log_pos h.lt; positivity
  have hc : 0 < directCost (2*m+1) r := by unfold directCost; positivity
  have H := nesterenko _ (0 : Fin (m+1)) (by simp [first,value]) _ _
    (mul_pos hw hd) (mul_pos hw hc) (direct_forms h hr hm)
  rw [mul_div_mul_left _ _ hw.ne'] at H
  exact H

end HigherLucas
