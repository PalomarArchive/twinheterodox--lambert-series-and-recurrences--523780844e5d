module

public import PrimeLambert.Mean
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
namespace PrimeLambert
open Finset Matrix


theorem interpolate {m : ℕ} (z : Fin m → ℝ) (hz : Function.Injective z) :
    ∃ c : Fin m → ℝ, ∀ k : ℕ, k < m → ∑ j, c j * z j ^ k = (k : ℝ) := by
  have h : IsUnit (vandermonde z) := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hz))
  obtain ⟨c,hc⟩ := vecMul_surjective_iff_isUnit.mpr h (fun i => (i.val : ℝ))
  refine ⟨c,fun k hk => ?_⟩
  simpa only [vecMul, dotProduct, vandermonde_apply] using congrFun hc ⟨k,hk⟩

theorem centered {m : ℕ} (z c : Fin m → ℝ)
    (hc : ∀ k : ℕ, k < m → ∑ j, c j * z j ^ k = (k : ℝ))
    (D : ℕ → ℕ) (s : Finset ℕ) (hD : ∀ i ∈ s, D i < m)
    (k : ℕ) (hk : k < m) :
    (k : ℝ) - avg s (fun i => (D i : ℝ)) =
      ∑ j, c j * (z j ^ k - avg s (fun i => z j ^ D i)) := by
  have hm : avg s (fun i => (D i : ℝ)) =
      ∑ j, c j * avg s (fun i => z j ^ D i) := by
    calc
      _ = avg s (fun i => ∑ j, c j * z j ^ D i) :=
        av_congr fun i hi => (hc (D i) (hD i hi)).symm
      _ = _ := by
        unfold avg
        rw [sum_comm, mul_sum]
        apply sum_congr rfl; intro j _
        rw [← mul_sum, mul_left_comm]
  simp_rw [mul_sub, sum_sub_distrib, hc k hk, hm]

end PrimeLambert
