module

public import HigherLucas.Main

@[expose] public section
noncomputable section
namespace HigherLucas
open Real Filter

open scoped goldenRatio

/-- Direct construction of ordinary integer forms at every integral trace. -/
theorem small_forms (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (m r : ℕ) (hr : 1 ≤ r) (hm : r ≤ m) :
    Forms (first (value b) m) (4*log b*directDecay (2*m+1) r)
      (4*log b*directCost (2*m+1) r) :=
  direct_forms ⟨hb,t,ht.symm⟩ hr hm

theorem trace_root (t : ℕ) (ht : 3 ≤ t) :
    let q := ((t:ℝ)-√((t:ℝ)^2-4))/2
    0 < q ∧ q < 1 ∧ (t:ℝ) = q⁻¹+q := by
  have h : (3:ℝ) ≤ t := by exact_mod_cast ht
  have hs := sq_sqrt (show 0 ≤ (t:ℝ)^2-4 by nlinarith)
  have hp := sqrt_nonneg ((t:ℝ)^2-4)
  have hu : √((t:ℝ)^2-4) < t := by nlinarith
  have hl : (t:ℝ)-2 < √((t:ℝ)^2-4) := by nlinarith
  dsimp
  have hq : 0 < ((t:ℝ)-√((t:ℝ)^2-4))/2 := by linarith
  refine ⟨hq,by linarith,?_⟩
  rw [← sub_eq_iff_eq_add,inv_eq_one_div,eq_div_iff hq.ne']
  linarith

def recurrence (t n : ℕ) : ℝ :=
  (Nat.rec (motive := fun _ ↦ ℝ × ℝ) (1+1,t)
    (fun _ v ↦ (v.2, (t:ℝ)*v.2-v.1)) n).1

theorem recurrence_eq (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹) (n : ℕ) :
    recurrence t n = b^n + (b^n)⁻¹ := by
  have hp := zero_lt_one.trans hb
  induction n using Nat.twoStepInduction with
  | zero => norm_num [recurrence]
  | one => simpa [recurrence] using ht
  | more n h₀ h₁ =>
    rw [show recurrence t (n+2) = t * recurrence t (n+1) - recurrence t n from rfl,
      h₀,h₁,ht,pow_succ,pow_succ,pow_succ]
    field_simp
    ring

theorem stride_converges (a : ℕ) (ha : 1 ≤ a) (k : ℕ) :
    Summable fun i : ℕ ↦ ‖((i:ℝ)+1)^k / (WeightedLucas.lucas (2*a*(i+1)):ℝ)‖ := by
  have hb : 1 < φ^(2*a) := one_lt_pow₀ one_lt_goldenRatio (by omega)
  apply (converges _ hb k).congr
  intro i
  rw [WeightedLucas.binet,show 2*a*(i+1)=2*(a*(i+1)) by ring,
    WeightedLucas.even_conj,← mul_assoc,pow_mul φ (2*a)]

end HigherLucas
