module

public import LambertDigits.Residues

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

theorem part (z : ℕ) :
    Int.fract ((z:ℝ)/width) = (↑(z%width):ℝ)/width := by
  have hw : (0:ℝ) < width := by norm_num [width]
  have he : (z:ℝ)/width = (↑(z%width):ℝ)/width + ↑(z/width) := by
    have hd : (↑(z%width):ℝ) + width * ↑(z/width) = z := by exact_mod_cast Nat.mod_add_div z width
    field_simp
    linarith only [hd]
  rw [he,Int.fract_add_natCast,Int.fract_eq_self,div_lt_iff₀ hw,one_mul]
  exact ⟨by positivity,by exact_mod_cast Nat.mod_lt z (by decide : 0 < width)⟩

theorem high_score (z : ℕ) :
    (score true z:ℝ) / width = 1 - Int.fract ((z:ℝ)/width) := by
  rw [part,score,ite_eq_left rfl,Nat.cast_sub (Nat.mod_lt _ (by decide : 0 < width)).le,sub_div,
    div_self (by norm_num [width] : (width:ℝ) ≠ 0)]

theorem low_score (z : ℕ) :
    (score false z:ℝ) / width =
      Int.fract ((z:ℝ)/width) + 1 - wrap (465/16384) ((z:ℝ)/width) := by
  rw [wrap,part,score,ite_eq_right (by decide : ¬false=true),Nat.cast_add,add_div]
  have he : (1:ℝ)-465/16384 ≤ ↑(z%width)/width ↔ ¬ z%width < width-lastBand := by
    rw [le_div_iff₀ (by norm_num [width] : (0:ℝ) < width)]
    norm_num [width,lastBand]
  simp only [he]
  by_cases h : z%width < width-lastBand
  · simp [h, show (width:ℝ) ≠ 0 by norm_num [width]]
  · simp [h]

theorem score_mean (N a : ℕ) (hn : 0 < N) (f : ℕ → ℕ)
    (hc : a * (N * width) ≤ 1000000 * ∑ i ∈ range N, f i) :
    (a:ℝ)/1000000 ≤ (∑ i ∈ range N, (f i:ℝ)/width) / N := by
  have hw : (0:ℝ) < width := by norm_num [width]
  have ht : (a:ℝ) * (N * (width:ℝ)) ≤ 1000000 * ∑ i ∈ range N, (f i:ℝ) := by
    exact_mod_cast hc
  rw [← sum_div]
  field_simp
  linarith only [ht]

end Digits
end LambertDigits
