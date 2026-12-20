module

public import LambertVariation.Slice

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

variable {S : Finset ℕ} {m k : ℕ} {t x : ℝ}

theorem ticket_aux (r : ℕ) (h : Legal plain S 1 t) (hk : 0 < k)
    (ht : 1/8 ≤ t) (hr : 4*t ≤ r) (hd : 2*coeff m*debt S ≤ 1) :
    Nonempty (Ticket m S (exp (4096*k*t)) (exp (-8*k)) (2*coeff m*debt S)) := by
  induction r generalizing S t k with
  | zero => simp only [Nat.cast_zero] at hr; linarith
  | succ r ih =>
    by_cases ht' : log 2 ≤ t
    · have ht0 := log_two_lower.trans ht'
      let T := S.filter fun p : ℕ => log p ≤ t/4
      let U := S.filter fun p : ℕ => ¬log p ≤ t/4
      have hh : U ∪ T = S := by rw [union_comm]; exact filter_union_filter_not_eq ..
      have hdt : Disjoint U T := disjoint_left.mpr fun _ hu ht =>
        (mem_filter.mp hu).2 (mem_filter.mp ht).2
      have he : debt S = debt U + debt T := by rw [← hh];exact sum_union hdt
      have hT : 2*coeff m*debt T ≤ 1 := (mul_le_mul_of_nonneg_left
        (le_trans (le_add_of_nonneg_left (debt_nn U)) he.symm.le)
        (mul_nonneg (by norm_num) (coeff_pos m).le)).trans hd
      have hu : Legal plain U 1 t := h.sub (filter_subset ..)
      have hs : ∀ p ∈ U, t/4 < log p := fun _ hp => lt_of_not_ge (mem_filter.mp hp).2
      have hy : Legal plain T 1 (t/4) := by
        refine ⟨h.fit.sub (filter_subset ..),fun _ hp => (mem_filter.mp hp).2,?_⟩
        intro p hp
        simpa [plain] using (mem_filter.mp hp).2
      have hk2 : 0 < 2*k := by positivity
      obtain ⟨H⟩ := ih hy hk2 (by linarith) (by push_cast at hr;linarith) hT
      obtain ⟨G⟩ := slice hu ht' hs hk m
      obtain ⟨F⟩ := G.join H hu.fit hy.fit hdt (exp_pos _).le
        ((exp_small hk2).trans (by norm_num)) (mul_nonneg (coeff_pos _).le (debt_nn _)) hT
      rw [← hh]
      apply F.relax (by rw [hh];exact h.fit)
      · exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) (combined_cost hk ht0)
      · linarith only [combined_loss hk,exp_pos (-16*(k:ℝ)),exp_pos (-8*(↑(2*k:ℕ):ℝ))]
      · rw [hh,he];exact le_of_eq (by ring)
    · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
        ht' ((log_le_log (by norm_num : (0:ℝ)<2)
          (by exact_mod_cast (h.fit.primes _ hp).two_le : (2:ℝ) ≤ p)).trans (h.size p hp))
      subst S
      have ht0 : 0 < t := by linarith
      refine ⟨⟨1,1,zero_lt_one,?_,?_,?_,?_⟩⟩
      · simp [allow,mark]
      · simp [vol]; positivity
      · intro I J inst f s _ i _
        exact (Charge.one _).raise (one_le_exp_iff.mpr (by positivity))
      · intro I J inst f s _ _
        have h1 : joint 1 f s = 1 := prod_eq_one fun _ _ => rfl
        rw [h1,mean_one I (by simp [modulus]),one_pow,sub_self,abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (coeff_pos _).le) (debt_nn _))
          zero_le_one

theorem majorant (h : Legal plain S 1 t) (ht : 1 ≤ t)
    (hd : 2*coeff m*debt S ≤ 1) :
    ∃ H : Ticket m S (exp (4096*t)) (1/16) (2*coeff m*debt S),
      exp (-257*t) ≤ H.x ∧ H.x ≤ 2*vol plain S := by
  obtain ⟨G⟩ := ticket_aux _ h (by decide : 0 < 1) (by linarith) (Nat.le_ceil (4*t)) hd
  have hs := exp_small (by decide : 0 < 1)
  simp only [Nat.cast_one,mul_one] at hs G
  obtain ⟨H⟩ := G.relax h.fit le_rfl hs le_rfl
  have hv := h.fit.vol_pos
  have hh := abs_le.mp H.near
  refine ⟨H,?_,by linarith⟩
  have hs' : √t ≤ t := by
    exact (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have h1 : exp (-t) ≤ 1/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp t]
  rw [show -257*t = -t+ -256*t by ring,exp_add]
  apply le_trans (mul_le_mul h1 ((exp_le_exp.mpr (show -256*t ≤ -256*√t by linarith)).trans
    (stratified h ht).1) (by positivity) (by norm_num))
  linarith

theorem debt_small {w : ℕ} (hw : 0 < w) (hs : ∀ p ∈ S, w < p) :
    debt S ≤ 1/(w:ℝ) := by
  let z (i : ℕ) := 1/((w:ℝ)+i)
  let T := S.image (fun p => p-(w+1))
  have ht : T ⊆ range (S.sup id + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have : p ≤ S.sup id := le_sup (f:=id) hp
    exact mem_range.mpr (by omega)
  have hn (i : ℕ) : 0 ≤ z i-z (i+1) := by
    unfold z
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast;linarith))
  have he : debt S ≤ ∑ i ∈ T, (z i-z (i+1)) := by
    unfold T;rw [sum_image]
    · refine sum_le_sum fun p hp => ?_
      have h1 := hs p hp
      have h2 : (w:ℝ)+↑(p-(w+1)) + 1 = p := by
        exact_mod_cast (by omega : w+(p-(w+1))+1=p)
      unfold z density
      push_cast
      rw [← add_assoc,h2,show (w:ℝ)+↑(p-(w+1)) = p-1 by linarith]
      have hp' : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1 < p)
      field_simp
      linarith
    · intro a ha b hb h
      have := hs a ha
      have := hs b hb
      dsimp at h
      omega
  refine (he.trans (sum_le_sum_of_subset_of_nonneg ht fun i _ _ => hn i)).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (show 0 ≤ z _ by unfold z; positivity)).trans_eq (by simp [z])

end LambertVariation.Mesh
