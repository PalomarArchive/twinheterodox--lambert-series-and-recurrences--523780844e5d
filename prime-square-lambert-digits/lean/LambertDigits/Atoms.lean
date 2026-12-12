module

public import LambertDigits.Support

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem atomless_iff (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    (∀ x : UnitAddCircle, law b a {x} = 0) ↔ Irrational (value b a) := by
  refine ⟨?_,atomless _ _ hb ha⟩
  rintro h ⟨q,hq⟩
  let : NullSingletonClass (law b a) := ⟨h⟩
  have hf := AddCircle.finite_torsion (1:ℝ) q.den_pos
  have hz : q.den • (value b a : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff,← hq,Rat.cast_def,nsmul_eq_mul]
    exact ⟨q.num,by rw [zsmul_eq_mul,mul_one,mul_div_cancel₀ _ (by exact_mod_cast q.den_pos.ne')]⟩
  have hs : (law b a).support ⊆ {u : UnitAddCircle | q.den • u = 0} := by
    rw [support_orbit b a hb ha]
    apply closure_minimal _ hf.isClosed
    rintro _ ⟨n,rfl⟩
    change q.den • (b^n • (value b a : UnitAddCircle)) = 0
    rw [smul_comm,hz,smul_zero]
  have hc := measure_union_null ((hf.subset hs).countable.measure_zero (law b a))
    (Measure.measure_compl_support (μ:=law b a))
  simp at hc

end LambertDigits
