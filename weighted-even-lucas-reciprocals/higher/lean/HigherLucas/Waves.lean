module

public import HigherLucas.Expansion

@[expose] public section
noncomputable section
namespace HigherLucas
open Real


variable {b q : ℝ} {m s : ℕ}

def leftWave (b : ℝ) (s : ℕ) (a : ℤ) (j : ℕ) :=
  (-1:ℝ)^j * (kernel s (b^(a - 2*j)) - 1)

def rightWave (b : ℝ) (s : ℕ) (a : ℤ) (j : ℕ) :=
  (-1:ℝ)^j * kernel s (b^(a + 2*j))

lemma kernel_upper {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ q) (hq : q < 1) (s : ℕ) :
    ‖kernel s x - 1‖ ≤ (s+1 : ℝ) / (1-q)^(s+1) * x := by
  have he := sub_pos.mpr (hl.trans_lt hq)
  have ht := sub_pos.mpr hq
  have hu : (1-x)^(s+1) ≤ 1 := pow_le_one₀ he.le (by linarith)
  have hd := one_add_mul_le_pow (show -2 ≤ -x by linarith) (s+1)
  rw [Real.norm_eq_abs, kernel, div_sub_one (by positivity), abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr hu) (by positivity)), div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
  rw [←sub_eq_add_neg] at hd
  push_cast at hd
  linarith

lemma left_summable (hb : 1 < b) (s : ℕ) : Summable (leftWave b s (-1)) := by
  have hp := inv_pos.mpr (zero_lt_one.trans hb)
  have ht := inv_lt_one_of_one_lt₀ hb
  have hg := summable_geometric_of_lt_one hp.le ht
  refine Summable.of_norm_bounded (hg.mul_left ((s+1 : ℝ) / (1-b⁻¹)^(s+1))) ?_
  intro i
  rw [leftWave,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    show (-1:ℤ)-2*i = -((↑(2*i+1:ℕ)):ℤ) by omega, zpow_neg,zpow_natCast,←inv_pow]
  have hl : b⁻¹^(2*i+1) ≤ b⁻¹ := pow_le_of_le_one hp.le ht.le (by omega)
  exact (kernel_upper (by positivity) hl ht s).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le ht.le (by omega))
      (div_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr ht.le) _)))

lemma wave_split (b : ℝ) (s : ℕ) :
    wave b s = leftWave b s (-1) + rightWave b s 1 := by
  funext i
  simp only [Pi.add_apply,wave,leftWave,rightWave,inv_pow,mul_add]
  rw [show (-1:ℤ)-2*i = -((↑(2*i+1:ℕ)):ℤ) by omega,
    show (1:ℤ)+2*i = ((↑(2*i+1:ℕ)):ℤ) by omega, zpow_neg,zpow_natCast]

lemma wave_parts (hb : 1 < b) (hs : s ≤ 2*m) :
    ∃ L R : ℝ, HasSum (leftWave b s (-1)) L ∧ HasSum (rightWave b s 1) R ∧
      L + R = combination b m s := by
  have hl := (left_summable hb s).hasSum
  have h := (wave_sum hb hs).sub hl
  simp only [wave_split, Pi.add_apply, add_sub_cancel_left] at h
  exact ⟨_,_,hl,h,by ring⟩

end HigherLucas
