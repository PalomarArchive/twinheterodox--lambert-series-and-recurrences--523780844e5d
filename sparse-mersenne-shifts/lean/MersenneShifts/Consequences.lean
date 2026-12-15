module
public import MersenneShifts.Sparse
public import MersenneShifts.Restore
@[expose] public section
open Filter Topology Asymptotics
noncomputable section
namespace MersenneShifts

/-- The explicit count after Theorem 1(i). -/
theorem doubling_count {x : ℝ} {u : ℕ → ℝ} (he : Expansion x u) (hd : Doubles u) (X : ℕ) :
    count u X ≤ 1 + Nat.log 2 X := by
  have h0 : u 0 = 0 := by
    rcases he.1 0 with h|⟨h1,h2⟩
    · exact h
    rw [pow_zero] at h2
    linarith
  rw [add_comm,← one_mul (Nat.log 2 X + 1)]
  apply dyadic h0
  intro i j hij hj h1 h2
  by_contra! h
  exact hj.not_ge (hd _ _ (by omega) h1 h2)

/-- Theorem 1(iii)'s bound implies a sublogarithmic count. -/
theorem below_log {u : ℕ → ℝ} {N B : ℕ}
    (hc : ∀ X : ℕ, N ≤ X → (count u X:ℝ) ≤ B*(Real.log X / Real.log (Real.log X))) :
    (fun X => (count u X:ℝ)) =o[atTop] (fun X => Real.log X) := by
  apply isLittleO_iff_nat_mul_le.mpr
  intro k
  have h := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,
    h.eventually (eventually_ge_atTop ((k:ℝ)*B+1))] with X hN hX hh
  change (k:ℝ)*B+1 ≤ Real.log (Real.log X) at hh
  have hp := Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast hX)
  simp only [Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (show (0:ℝ) ≤ count u X by positivity)]
  apply (mul_le_mul_of_nonneg_left (hc X hN) (Nat.cast_nonneg k)).trans
  rw [← mul_assoc,← mul_div_assoc, div_le_iff₀ (by linarith [show (0:ℝ) ≤ k*B by positivity])]
  rw [mul_comm _ (Real.log (X:ℝ))]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

/-- Section 12. Restoring the ordinary denominators in any sparse
expansion of one half gives a rational sum exactly when changes stop. -/
theorem restore_half {u : ℕ → ℝ} (he : Expansion (1/2) u)
    (hu : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4) {N B : ℕ}
    (hc : ∀ X : ℕ, N ≤ X → (count u X:ℝ) ≤ B*(Real.log X / Real.log (Real.log X))) :
    (∃ y : ℚ, HasSum (restoredTerm u) (y:ℝ)) ↔ (changeSet u).Finite := by
  have hx : Expansion ((1/2:ℚ):ℝ) u := by push_cast; exact he
  obtain ⟨hf,hi⟩ := restore_sparse hx hu (below_log hc)
  refine ⟨?_,hf⟩
  rintro ⟨y,hy⟩
  by_contra hin
  obtain ⟨z,hz,hl⟩ := hi hin
  exact hl.irrational ⟨y,hy.unique hz⟩

end MersenneShifts
