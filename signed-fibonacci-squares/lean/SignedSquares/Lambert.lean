module

public import SignedSquares.Theorem
public import WeightedLucas.Lucas

@[expose] public section
noncomputable section
namespace SignedSquares
open Filter Topology Finset QChi3.Denom
variable {b : ℝ}

theorem g2_sum (hb : 1 < b) : Summable (fun n : ℕ ↦ g2 (b^n)) := by
  have hp : 0 < b := by linarith
  have h := inv_lt_one_of_one_lt₀ hb
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (inv_nonneg.mpr hp.le) h).div_const
    ((1-b⁻¹)^2))
  intro n
  by_cases hn : n = 0
  · simp only [hn,pow_zero,g2,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,div_zero,norm_zero]
    positivity
  have he : g2 (b^n) = b⁻¹^n / (1-b⁻¹^n)^2 := by
    rw [g2,inv_pow,show 1-(b^n)⁻¹ = -(1-b^n)/b^n by field_simp;ring]
    field_simp
  have hl := pow_le_of_le_one (inv_nonneg.mpr hp.le) h.le hn
  rw [he,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith))
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem limit_S (hb : 1 < b) :
    Tendsto (fun a : ℕ ↦ S b (3*a)) atTop (𝓝 (xi b)) := by
  have hz : 1 < ‖(b:ℂ)‖ := by simpa [Real.norm_eq_abs,abs_of_pos (show 0 < b by linarith)] using hb
  have hl : Tendsto (fun a : ℕ ↦ S (b:ℂ) (3*a)) atTop (𝓝 (Z (b:ℂ))) := by
    have h := (err_limit_pow hz 1).const_sub (Z (b:ℂ))
    rw [sub_zero] at h
    apply h.congr
    intro a
    rw [err_pow,div_eq_mul_inv,← inv_pow,mul_comm]
    have he := tail_step hz 0 (3*a)
    rw [tail_zero hz,show nu (b:ℂ) 0 = 0 by simp [nu],zero_add] at he
    linear_combination he
  rw [real_eq b hb] at hl
  have h := (Complex.continuous_re.tendsto _).comp hl
  rw [Complex.ofReal_re] at h
  apply h.congr
  intro a
  change (S (b:ℂ) (3*a)).re = _
  rw [show S (b:ℂ) (3*a) = Complex.ofReal (S b (3*a)) by simp [S,g2],Complex.ofReal_re]

theorem paired (hb : 1 < b) : HasSum (fun k : ℕ ↦
    g2 (b^(3*k+1)) - g2 (b^(3*k+2))) (xi b) := by
  have h i := (g2_sum hb).comp_injective
    (show Function.Injective (fun k : ℕ ↦ 3*k+i) by intro x y;dsimp;omega)
  refine ((h 1).sub (h 2)).hasSum_iff.mpr ?_
  apply tendsto_nhds_unique ((h 1).sub (h 2)).hasSum.tendsto_sum_nat
  apply (limit_S hb).congr
  intro a
  induction a with
  | zero => simp [S]
  | succ a ih =>
    rw [sum_range_succ,← ih]
    apply Complex.ofReal_injective
    simpa [Function.comp_apply,S,g2,sub_eq_add_neg,add_assoc] using next_S (b:ℂ) a

theorem signed (hb : 1 < b) : HasSum (fun n : ℕ ↦ (QChi3.chi n:ℝ)*g2 (b^n)) (xi b) := by
  have hs : Summable (fun n : ℕ ↦ (QChi3.chi n:ℝ)*g2 (b^n)) := by
    apply Summable.of_norm_bounded (g2_sum hb).norm
    intro n
    unfold QChi3.chi
    split_ifs <;> simp
  have ht := hs.hasSum.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 3*n+1 by omega) tendsto_id)
  have he := tendsto_nhds_unique ht ((limit_S hb).congr (by
    intro n
    simp only [Function.comp_apply,S,show Icc 1 (3*n) = Ico 1 (3*n+1) by ext; simp,sum_Ico_eq_sub _ (by omega : 1 ≤ 3*n+1)]
    simp [QChi3.chi]))
  exact he ▸ hs.hasSum

end SignedSquares
