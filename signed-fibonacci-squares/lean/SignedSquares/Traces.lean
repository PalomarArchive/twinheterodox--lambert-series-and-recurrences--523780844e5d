module

public import SignedSquares.Fibonacci

@[expose] public section
noncomputable section
namespace SignedSquares
open Real IntermediateField QChi3.Denom

def U (T : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => T*U T (n+1)-U T n

def traceSeries (T : ℕ) := ∑' n : ℕ, (QChi3.chi n:ℝ)/(U T n:ℝ)^2

theorem trace_binet (T : ℕ) {x : ℝ} (hx : 1 < x) (ht : (T:ℝ) = x+x⁻¹) (n : ℕ) :
    (U T n:ℝ) = (x^n-(x^n)⁻¹)/(x-x⁻¹) := by
  have hn : 0 < x := by linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one =>
    have hd := sub_ne_zero.mpr ((inv_lt_one_of_one_lt₀ hx).trans hx).ne'
    simp [U,div_self hd]
  | more n h k =>
    rw [U, Int.cast_sub,Int.cast_mul, Int.cast_natCast,k,h,ht,pow_add x n 2,pow_succ x n]
    rw [← mul_div_assoc,← sub_div]
    congr 1
    field_simp
    ring

theorem trace_identity (T : ℕ) {x : ℝ} (hx : 1 < x) (ht : (T:ℝ) = x+x⁻¹) :
    traceSeries T = ((T:ℝ)^2-4) * xi (x^2) := by
  have hn : 0 < x := by linarith
  have hd : (T:ℝ)^2-4 = (x-x⁻¹)^2 := by rw [ht];field_simp;ring
  have hs := signed (one_lt_pow₀ hx (by decide : (2:ℕ) ≠ 0))
  rw [traceSeries,← hs.tsum_eq,← tsum_mul_left,hd]
  refine tsum_congr fun n ↦ ?_
  rw [trace_binet T hx ht,mul_left_comm,← pow_mul,pow_mul' x 2 n,← reciprocal _ _ (pow_ne_zero n hn.ne'),
    ← mul_div_assoc,mul_one]

theorem two_mem (F : IntermediateField ℚ ℝ) : (2:ℝ) ∈ F := by
  rw [show (2:ℝ)=1+1 by norm_num]
  exact add_mem (one_mem _) (one_mem _)

theorem four_mem (F : IntermediateField ℚ ℝ) : (4:ℝ) ∈ F := by
  rw [show (4:ℝ)=2+2 by norm_num]
  exact add_mem (two_mem _) (two_mem _)

theorem traces (T : ℕ) (hT : 3 ≤ T) : traceSeries T ∉ ℚ⟮√((T:ℝ)^2-4)⟯ := by
  let t : ℝ := T
  let d := √(t^2-4)
  let x := (t+d)/2
  have ht : 3 ≤ t := by unfold t;exact_mod_cast hT
  have hp : 0 < t^2-4 := by nlinarith
  have hd : d^2 = t^2-4 := Real.sq_sqrt hp.le
  have hx : 1 < x := by unfold x;linarith [show 0 ≤ d from sqrt_nonneg _]
  have hn : 0 < x := by linarith
  have hi : x⁻¹ = (t-d)/2 := by
    rw [inv_eq_one_div,div_eq_iff hn.ne']
    unfold x
    nlinarith
  have he : t = x+x⁻¹ := by rw [hi];unfold x;ring
  have hb : 1 < x^2 := one_lt_pow₀ hx (by decide)
  have hm : ((T^2-2:ℕ):ℝ) = x^2+(x^2)⁻¹ := by
    rw [Nat.cast_sub (by nlinarith),Nat.cast_pow,Nat.cast_ofNat,← inv_pow,hi]
    change t^2-2 = _
    unfold x
    nlinarith
  have hf : ℚ⟮d⟯ ≤ ℚ⟮x^2⟯ := by
    apply adjoin_simple_le_iff.mpr
    have h : d = (2*x^2-t^2+2)/t := by
      apply (eq_div_iff (by linarith : t ≠ 0)).mpr
      unfold x
      nlinarith
    rw [h]
    have hg := mem_adjoin_simple_self ℚ (x^2)
    have h₂ : (2:ℝ) ∈ ℚ⟮x^2⟯ := two_mem _
    have ht' : t ∈ ℚ⟮x^2⟯ := IntermediateField.natCast_mem ℚ⟮x^2⟯ T
    exact div_mem (add_mem (sub_mem (mul_mem h₂ hg) (pow_mem ht' 2)) h₂) ht'
  rw [trace_identity T hx he]
  refine scaled_exclusion hb hm hf (t^2-4) ?_ hp.ne'
  exact sub_mem (pow_mem (IntermediateField.natCast_mem _ T) 2)
    (four_mem _)

end SignedSquares
