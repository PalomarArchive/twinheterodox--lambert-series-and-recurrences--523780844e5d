module

public import OddLambert.Expansion

@[expose] public section
noncomputable section
namespace OddLambert
open Finset LucasInd

variable {t : ℝ}

theorem small (ht : Good 1 1 t) : t < 1 :=
  ht.2.2.2.trans_lt (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)

theorem double_pos (ht : Good 1 1 t) {c h : ℤ} (hc : 0 ≤ c) (hh : 0 ≤ h) :
    Summable (Function.uncurry (cell t c h)) := by
  have ht0 := ht.2.2.1
  have hn : 0 ≤ Function.uncurry (cell t c h) := by
    rintro ⟨n, k⟩
    change 0 ≤ cell t c h n k
    unfold cell
    positivity
  rw [summable_prod_of_nonneg hn]
  have : Fact (Analytic.Sign 1) := ⟨Or.inl rfl⟩
  have : Fact (Analytic.GoodT t) := ⟨ht.2.2⟩
  refine ⟨fun n => (row ht0 (small ht) c h n).summable, ?_⟩
  refine (Analytic.summable_psi (t := t) (ε := 1) (δ := 1) (c₃ := c) (c₁ := h)).congr fun n => ?_
  exact (row ht0 (small ht) c h n).tsum_eq.symm

theorem double (ht : Good 1 1 t) (c h : ℤ) :
    Summable (Function.uncurry (cell t c h)) := by
  have hp := (double_pos ht (c := 1) (h := 0) (by decide) le_rfl).mul_left (c : ℝ)
  have hq := (double_pos ht (c := 0) (h := 1) le_rfl (by decide)).mul_left (h : ℝ)
  refine (hp.add hq).congr ?_
  rintro ⟨n, k⟩
  simp only [Function.uncurry_apply_pair, cell, Int.cast_one, Int.cast_zero]
  ring

theorem col {b : ℕ} (hb : 2 ≤ b) (c h : ℤ) (k : ℕ) :
    HasSum (fun n => cell (b : ℝ)⁻¹ c h n k)
      (((c : ℝ)*k*(k+1)+h) / ((b : ℝ)^(2*k+1)-1)) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  let y := (b : ℝ) ^ (2*k+1)
  have hy : 1 < y := one_lt_pow₀ hb1 (by omega)
  have h0 : 0 < y := by linarith
  have hh := (hasSum_geometric_of_lt_one (inv_pos.mpr h0).le (inv_lt_one_of_one_lt₀ hy)).mul_left
    (((c : ℝ)*k*(k+1)+h)*y⁻¹)
  have he : 1 - y⁻¹ = (y-1)/y := by field_simp
  rw [he, inv_div, show (↑c * (k : ℝ) * (k+1)+h)*y⁻¹*(y/(y-1)) =
      ((c : ℝ)*k*(k+1)+h) / (y-1) by field_simp] at hh
  refine hh.congr_fun fun n => ?_
  rw [cell, inv_pow, pow_succ]
  unfold y
  ring

theorem mixed_series {b : ℕ} (hb : 2 ≤ b) (ht : Good 1 1 ((b : ℝ)⁻¹)) (c h : ℤ) :
    HasSum (fun k : ℕ => ((c : ℝ)*k*(k+1)+h) / ((b : ℝ)^(2*k+1)-1))
      (XiR 1 1 c h ((b : ℝ)⁻¹)) := by
  have hs := double ht c h
  have he := hs.tsum_prod
  simp only [Function.uncurry_apply_pair, (row ht.2.2.1 (small ht) c h _).tsum_eq] at he
  have hh := hs.prod_symm.hasSum.prod_fiberwise (col hb c h)
  rw [← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) (Function.uncurry (cell (b : ℝ)⁻¹ c h))] at he
  rw [XiR, ← he]
  exact hh

end OddLambert
