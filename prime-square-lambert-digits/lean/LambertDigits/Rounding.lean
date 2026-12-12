module

public import LambertDigits.Binary

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def coeff := selection squares

def grid (k J : ℕ) (x : Ω) : ℝ :=
  ∑ d ∈ range J, (⌊(2:ℝ)^k * randomTerm 2 coeff d x⌋:ℝ) / 2^k

def rounded (k J n : ℕ) : ℝ :=
  ∑ d ∈ range J, (⌊(2:ℝ)^k * ((coeff d:ℝ) * phase 2 d n)⌋:ℝ) / 2^k

theorem wt_nonneg (d : ℕ) : 0 ≤ weight coeff d := by unfold weight;positivity

theorem wt_sum : Summable (weight coeff) := sparse_squares.2.2.2

theorem unit_interval (d : ℕ) (x : Ω) :
    0 ≤ randomTerm 2 coeff d x ∧ randomTerm 2 coeff d x < 1 := by
  by_cases h : d ∈ squares
  · have hd := sparse_squares.2.1 d h
    have he := residue_lt d (by omega) x
    have hp := SparseLambert.power 2 d le_rfl (by omega)
    simp only [randomTerm,coeff,selection,ite_eq_left h,Int.cast_one,one_mul]
    refine ⟨SparseLambert.nonnegative 2 d _ le_rfl,?_⟩
    rw [phase,Nat.mod_eq_of_lt he,div_lt_one (by linarith)]
    have hh : (2:ℝ)^(residue d x + 1) ≤ 2^d := pow_le_pow_right₀ (by norm_num) he
    have hs : (2:ℝ)^2 ≤ 2^d := pow_le_pow_right₀ (by norm_num) hd
    rw [pow_succ] at hh
    norm_num at hp ⊢
    linarith
  simp [randomTerm,coeff,selection,h]

theorem coord_mean (d : ℕ) :
    (∫ x, randomTerm 2 coeff d x ∂uniform) = weight coeff d := by
  have ht := term_mean 2 coeff d le_rfl
  simp only [Real.norm_eq_abs,abs_of_nonneg (unit_interval d _).1] at ht
  norm_num at ht
  exact ht

theorem full_mean :
    Integrable (randomSum 2 coeff) uniform ∧
    (∫ x, randomSum 2 coeff x ∂uniform) = ∑' d, weight coeff d := by
  have h : (∫ x, randomSum 2 coeff x ∂uniform) = ∑' d, weight coeff d := by
    have hf : ∀ d, Integrable (randomTerm 2 coeff d) uniform :=
      fun d => (term_continuous _ _ d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hs : Summable (fun d => ∫ x, ‖randomTerm 2 coeff d x‖ ∂uniform) := by
      simp_rw [term_mean 2 coeff _ le_rfl]
      exact wt_sum.div_const _
    unfold randomSum
    rw [← integral_tsum_of_summable_integral_norm hf hs]
    simp_rw [coord_mean]
  refine ⟨?_,h⟩
  by_contra hn
  have hp : 0 < weight coeff 4 := by
    have he : 4 ∈ squares := ⟨2,Nat.prime_two,rfl⟩
    norm_num [weight,coeff,selection,he]
  exact (hp.trans_le (wt_sum.le_tsum 4 (fun j _ => wt_nonneg j))).ne (h.symm.trans (integral_undef hn)).symm

theorem rotate_phase (d k : ℕ) (x : Ω) :
    Int.fract ((2:ℝ)^k * randomTerm 2 coeff d x) =
      randomTerm 2 coeff d (k • step+x) := by
  have h : (randomTerm 2 coeff d (k • step+x) : UnitAddCircle) =
      2^k • (randomTerm 2 coeff d x : UnitAddCircle) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,add_comm _ step,add_assoc,pow_succ',mul_smul,← ih]
      generalize k • step + x = y
      by_cases hd : d=0
      · simp [hd,randomTerm,phase]
      have he := residue_shift d 1 (by omega) y
      rw [one_smul,add_comm 1] at he
      rw [randomTerm,randomTerm,he,phase_period,one_term 2 _ _ _ le_rfl]
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  have hi : ∀ r : ℝ, 0 ≤ r ∧ r < 1 → r ∈ Set.Ico 0 (0+(1:ℝ)) := by simp
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (hi _ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
    (hi _ (unit_interval d _))).mp
  rw [AddCircle.coe_fract,h]

end LambertDigits
