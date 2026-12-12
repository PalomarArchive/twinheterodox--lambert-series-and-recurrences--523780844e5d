module

public import SignedSquares.Limits

@[expose] public section
noncomputable section
namespace SignedSquares
open LambertAlgebraic (norm_base)
open Polynomial Finset QChi3.Denom Filter Topology
variable {z : ℂ} {P Q : ℂ[X]} {K : ℕ}

theorem residual_limit (hz : 1 < ‖z‖) (m : ℕ) (hp : ∀ i < m, LpolyLinear z (X^i*P) = 0) :
    Tendsto (fun a : ℕ ↦ (z^(3*a))^m * err z a P) atTop (𝓝 0) := by
  apply (err_limit hz (X^m*P)).congr
  intro a
  induction m with
  | zero => simp
  | succ m ih =>
    rw [err_mul_X hz,hp m (by omega),sub_zero,ih (fun i hi ↦ hp i (by omega)),pow_succ',mul_assoc]

/-- The K-M missing nodes give K-M vanishing moments at infinity. -/
theorem consecutive (hz : 1 < ‖z‖) (hp : Defect z K P) (hq : Defect z (K+1) Q) :
    Related z P Q := by
  let m := K - QChi3.Mk K
  have h₀ : QChi3.Mk K ≤ QChi3.Mk (K+1) := by unfold QChi3.Mk;omega
  have h₁ : m ≤ K+1-QChi3.Mk (K+1) := by unfold m QChi3.Mk;omega
  obtain ⟨A,_,he⟩ := cross_poly (k := K) hz hp.2.1.le (Nat.le_of_lt_succ hq.2.1)
  have ha : A = 0 := by
    by_contra hn
    have hd : QChi3.Mk K ≤ A.natDegree := by
      by_contra! hh
      apply hn
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
        (s := Icc 1 (QChi3.Mk K)) (distinct_nodes hz).injOn ?_ ?_
      · rw [degree_eq_natDegree hn,Nat.card_Icc,Nat.add_sub_cancel]
        exact_mod_cast hh
      intro i hi
      have hi' := mem_Icc.mp hi
      rw [he,cross,hp.2.2.1 i hi,hq.2.2.1 i (mem_Icc.mpr ⟨hi'.1,hi'.2.trans h₀⟩),mul_zero,mul_zero,sub_self]
    have hP := residual_limit hz m hp.2.2.2
    have hQ := residual_limit (P := Q) hz m fun i hi ↦ hq.2.2.2 i (hi.trans_le h₁)
    have h := ((eval_ratio hz (show P.natDegree ≤ A.natDegree+m by
        have := hp.2.1;unfold m;omega)).mul hQ).sub
      ((eval_ratio hz (show Q.natDegree ≤ A.natDegree+m by
        have := hq.2.1;unfold m;omega)).mul hP)
    rw [mul_zero,mul_zero,sub_zero] at h
    apply leadingCoeff_ne_zero.mpr hn
    apply tendsto_nhds_unique (eval_ratio hz (le_refl A.natDegree))
    apply h.congr
    intro a
    rw [he,cross,pow_add]
    have := norm_base hz
    field_simp
  intro a
  exact sub_eq_zero.mp ((he a).symm.trans (by simp [ha]))

theorem chain (hz : 1 < ‖z‖) (Q : ℕ → ℂ[X]) (hq : ∀ j, Defect z (K+j) (Q j)) (j : ℕ) :
    Related z (Q 0) (Q j) := by
  induction j with
  | zero => exact fun _ ↦ rfl
  | succ j ih => exact ih.trans (consecutive hz (hq j) (hq (j+1))) hz (hq j).1

end SignedSquares
