module

public import ReciprocalMass.One

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Scale
open scoped Classical

variable {u a C r : ℝ} {S U : Finset ℕ} {f : Weight}

theorem unit_nn (v : ℕ) : 0 ≤ unitMass v := by unfold unitMass; positivity

theorem zone_part (h : Zone U unitMass r u) (ha : a ≤ u)
    (hs : S ⊆ U) (hp : ∀ v ∈ S, radius a ≤ v ∧ (v:ℝ) < radius u) :
    ∑ v ∈ S, unitMass v ≤ r*(u-a) := by
  have hz := h a ha
  rw [← sum_filter] at hz
  exact (sum_le_sum_of_subset_of_nonneg (fun v hv => mem_filter.mpr ⟨hs hv,hp v hv⟩)
    (fun v _ _ => unit_nn v)).trans hz

theorem layer_step (k : ℕ) :
    exp ((↑(k+1:ℕ):ℝ)/4) * exp (-(k:ℝ)) ≤
      8 * (exp (-(k:ℝ)/2) - exp (-↑(k+1:ℕ)/2)) := by
  have h₁ : exp ((↑(k+1:ℕ):ℝ)/4) * exp (-(k:ℝ)) ≤ 2*exp (-(k:ℝ)/2) := by
    rw [← exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show exp (1/4) ≤ 2 by
      rw [← le_log_iff_exp_le (by norm_num)]; linarith [log_two_gt_d9]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₂ : (3/2:ℝ)*exp (-↑(k+1:ℕ)/2) ≤ exp (-(k:ℝ)/2) := by
    refine le_trans (mul_le_mul_of_nonneg_right (show (3/2:ℝ) ≤ exp (1/2) by
      linarith [add_one_le_exp (1/2)]) (exp_pos _).le) ?_
    rw [← exp_add,exp_le_exp]
    push_cast
    linarith
  linarith [exp_pos (-(k:ℝ)/2)]

def inner (S : Finset ℕ) (u : ℝ) (k : ℕ) :=
  S.filter fun v : ℕ => (v:ℝ) < radius (u-exp (-k))

theorem layers (n : ℕ) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (hz : Zone U unitMass r u) (hs : S ⊆ U) (hu : ∀ v ∈ S, (v:ℝ) < radius u)
    (hf : ∀ k : ℕ, k ≤ n → ∀ v ∈ S, (v:ℝ) ≤ radius (u-exp (-k)) →
      f v ≤ C * exp ((k:ℝ)/4) * unitMass v) :
    ∑ v ∈ inner S u n, f v ≤
      C * ((∑ v ∈ S, unitMass v) + 8*r*(1-exp (-(n:ℝ)/2))) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,zero_div,exp_zero,sub_self,mul_zero,add_zero]
    refine le_trans (sum_le_sum fun v hv => hf 0 le_rfl v (mem_filter.mp hv).1
      (mem_filter.mp hv).2.le) ?_
    simp only [Nat.cast_zero,zero_div,exp_zero,mul_one,← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (filter_subset ..) fun v _ _ => unit_nn v) hc
  | succ n ih =>
    have hsub : inner S u n ⊆ inner S u (n+1) := by
      intro v hv
      obtain ⟨hv',hl⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hv',hl.trans_le (radius_mono
        (sub_le_sub_left (exp_le_exp.mpr (by push_cast; linarith)) _))⟩
    let F := inner S u (n+1) \ inner S u n
    have h₁ (v) (hv : v ∈ F) := mem_filter.mp (mem_sdiff.mp hv).1
    have hm : ∑ v ∈ F, unitMass v ≤ r * exp (-n) := by
      have h := zone_part (S := F) hz (sub_le_self _ (exp_pos (-n)).le)
        (fun v hv => hs (h₁ v hv).1)
        (fun v hv => ⟨le_of_not_gt (fun h => (mem_sdiff.mp hv).2
          (mem_filter.mpr ⟨(h₁ v hv).1,h⟩)),hu v (h₁ v hv).1⟩)
      simpa only [sub_sub_cancel] using h
    have h₂ : ∑ v ∈ F, f v ≤ C * (8*r*(exp (-(n:ℝ)/2)-exp (-↑(n+1:ℕ)/2))) := by
      refine le_trans (sum_le_sum fun v hv =>
        hf (n+1) le_rfl v (h₁ v hv).1 (h₁ v hv).2.le) ?_
      rw [← mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
      nlinarith only [mul_le_mul_of_nonneg_left (layer_step n) (mul_nonneg hc hr)]
    rw [← sum_sdiff hsub]
    have hi := ih (fun k hk => hf k (Nat.le_succ_of_le hk))
    unfold F at h₂
    linarith only [h₂,hi]

end ReciprocalMass.Sieve
