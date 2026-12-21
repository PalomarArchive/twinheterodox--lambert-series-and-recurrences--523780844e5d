module

public import FormPrimes.Power.Allowance

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Modular Real
namespace Law

variable {ι : Type} {T : Finset ι} {y : ι → ℕ} {Q D k W : ℕ} {F B t C : ℝ}
  (u : Law T y Q F B) {A : Rules} {S : Finset ℕ} {Y : RowPoly D}

include u

theorem tally (h : Legal A S 1 t) (ht : 1 ≤ t) (hD : 0 < D) (hc : LiftBound D C)
    (hy : ∀ v ∈ T, (y v).Coprime (packet S)) (hq : (packet S).Coprime Q)
    (hr : (W:ℝ)^2*exp (4096*t) ≤ F) (hb : 0 ≤ B)
    (hk : 1 ≤ k) (hw : log ((W:ℝ)^2) ≤ k*t) (hp : Protect A S Y t k)
    (hu : ∀ v ∈ T, (y v).Coprime Y.constant.natAbs)
    (ha : ∀ v ∈ T, (Y.value (y v)).natAbs.Coprime Q) :
    ∑ v ∈ T, (Y.tally W (y v):ℝ)*allow A S (y v) ≤
      C * factorCost D k * B * (2*vol A S*T.card) := by
  let U := permitted Q W k t
  let E := Sieve.short (W^2) U
  let g (d : ℕ) (v : ι) := mark (d ∣ Y.trimmed (y v))
  have hr' (d) (hd : d ∈ E) : (d:ℝ)*exp (4096*t) ≤ F := by
    have h₁ := (mem_Icc.mp (mem_filter.mp hd).1).2
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h₁ : (d:ℝ) ≤ (W:ℝ)^2)
      (exp_pos _).le).trans hr
  have h1 := u.average h ht hD hc hy hq (Sieve.closed_short (W^2) U)
    (fun p h => (mem_filter.mp h).2.1) (fun d hd => (mem_filter.mp hd).2)
    (fun _ hd => permitted_coprime hd) hr' g
    (fun d _ _ => ⟨(Y.target d).choose,fun v hv => Y.unit_test hD (hu v hv)⟩)
  have hv := h.fit.vol_pos
  refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (permitted_cost D Q hk ht hw) (zero_le_one.trans hc.1))
    hb) (by positivity)))
  refine sum_le_sum fun v hv => ?_
  by_cases hn : ∀ p ∈ S, (y v:ZMod p) ∉ A p
  · exact mul_le_mul_of_nonneg_right (Y.compare (hp.permitted (hy v hv) (ha v hv) hn)) (mark_nn _)
  simp [allow,hn]

end Law

end PowerClasses
