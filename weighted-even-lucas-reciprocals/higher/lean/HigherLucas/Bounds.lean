module

public import HigherLucas.Values

@[expose] public section
noncomputable section
namespace HigherLucas
open Real Filter Finset


theorem forms_of_inputs (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (m r : ℕ) (hi : Inputs b m r) :
    Forms (first (value b) m) (4*log b*decay (2*m+1) r) (4*log b*cost (2*m+1) r) := by
  intro ε he
  filter_upwards [hi (ε/2) (by positivity)] with k hk
  obtain ⟨p,p',f,g,h,l,hg,hp,⟨hl,hu⟩,hp',hs,hs'⟩ := hk
  let x := b⁻¹
  let e := (2*k+1)*(r-1)
  let C := centered x f (2*m).factorial h
  have hx : 0 < x := inv_pos.mpr (by linarith)
  have hx' : x < 1 := inv_lt_one_of_one_lt₀ hb
  have ht' : x+x⁻¹=t := by rw [show x = b⁻¹ from rfl,inv_inv,ht,add_comm]
  have hc (j : Fin (m+1)) : ∃ M : ℤ, C*x^e*p j = M := by
    rw [mul_assoc]
    exact center x hx hx' t ht' (2*k+1) e ⟨k,rfl⟩ _ _ (hp j).1 f g _ h l hg (hp j).2
  choose L hL using hc
  refine ⟨L,?_,?_⟩
  · intro j
    rw [← hL,abs_mul]
    apply (mul_le_mul hu (hp' j) (abs_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,cost]; apply le_of_eq;congr 1;ring
  simp only [← hL, mul_assoc (C*x^e), ← mul_sum]
  rw [abs_mul]
  constructor
  · apply LE.le.trans _ (mul_le_mul hl hs (exp_pos _).le (abs_nonneg _))
    rw [← exp_add,decay]; apply le_of_eq;congr 1;ring
  · apply (mul_le_mul hu hs' (abs_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,decay]; apply le_of_eq;congr 1;ring

theorem cost_pos (m r : ℕ) : 0 < cost (2*m+1) r := by
  have hp : 0 < 6*((2:ℝ)*m+1)-2 := by linarith [(Nat.cast_nonneg (α:=ℝ) m)]
  unfold cost height
  positivity

theorem rank_bound (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (m r : ℕ) (hi : Inputs b m r) (ha : 0 < decay (2*m+1) r) :
    1 + decay (2*m+1) r / cost (2*m+1) r ≤ (rho (value b) m : ℝ) := by
  have hw : 0 < 4*log b := by have := log_pos hb; positivity
  have h := nesterenko _ (0 : Fin (m+1)) (by simp [first,value]) _ _
    (mul_pos hw ha) (mul_pos hw (cost_pos m r)) (forms_of_inputs b hb t ht m r hi)
  rw [mul_div_mul_left _ _ hw.ne'] at h
  exact h

theorem rank_three (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (hi : Inputs b 10 3) : 3 ≤ rho (value b) 10 := by
  have hc := cost_pos 10 3
  have hd : cost (2*(10:ℕ)+1) (3:ℕ) < decay (2*(10:ℕ)+1) (3:ℕ) := by
    norm_num [cost,decay,height]
    field_simp
    nlinarith [pi_gt_d2]
  have h := rank_bound b hb t ht 10 3 hi (hc.trans hd)
  have h' := (one_lt_div hc).mpr hd
  have : (2:ℝ) < rho (value b) 10 := by linarith
  exact_mod_cast this

end HigherLucas
