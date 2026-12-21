module

public import FormPrimes.Power.Control

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Real

/-- Numerical conditions for estimating moments through level Z^M after
selecting a unit residue class. The last condition bounds the cost of lifting. -/
structure Smooth (P : Finset ℕ) (Q : ℕ) (Z ρ η : ℝ) (k M : ℕ) : Prop where
  hz : 1 < Z
  mp : 1 ≤ M
  draws : 8*M ≤ k
  positive : P.Nonempty
  primes : P ⊆ window Z
  orthogonal : ∀ p ∈ P, Nat.Coprime p Q
  rho : 0 ≤ ρ
  eta : 0 ≤ η
  marker : Marker P Q Z ρ
  saving : (Q+Z)^2*Q*ρ^k ≤ 1
  lifting : (Z^M)^2*Q*η^k ≤ 1

namespace Smooth
variable {P : Finset ℕ} {k M Q : ℕ} [NeZero Q] {Z ρ η F D B : ℝ} {I : Finset Tone}
  (u : Smooth P Q Z ρ η k M)

include u

theorem uniform : Q*ρ^k ≤ 1/2 := by
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
  have ht : (2:ℝ) ≤ (Q+Z)^2 := by nlinarith [u.hz]
  have hr := u.rho
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ Q*ρ^k by positivity),u.saving]

theorem count (hF : 1 ≤ F) (hf : F ≤ Z^M) (hD : F ≤ D)
    (hd : F^2 ≤ D ∨ F^2 ≤ Z)
    (hI : ∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ F)
    (hs : ∀ A : Finset Tone, (∀ x ∈ A, (x.level:ℝ) ≤ D) → ∑ x ∈ A, bias P x ^ k ≤ B) :
    ∑ x ∈ I, envelope P Q k η x ≤ 4 * (B + 2) := by
  have hr := u.rho
  have he := u.eta
  have hz := u.hz
  have h (R : ℝ) := envelope_sum u.marker (R:=R) (η:=η) (I:=I) (D:=D) (k:=k) (M:=B) (F:=F)
  have he' : F^2*Q*η^k ≤ 1 := le_trans (by gcongr) u.lifting
  by_cases ht : F ≤ Q + Z
  · have hr' : F^2*Q*ρ^k ≤ 1 := le_trans (by gcongr) u.saving
    refine (h ρ hr he hF hD (Or.inr ⟨le_rfl,hd⟩) hI hs).trans ?_
    linarith
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
  have hj : F*Q ≤ D := by
    rcases hd with hd|hd
    · exact le_trans (by rw [sq]; gcongr; linarith) hd
    nlinarith
  have hk : k ≠ 0 := by have := u.draws; have := u.mp; omega
  refine (h 0 le_rfl he hF hD (Or.inl hj) hI hs).trans ?_
  rw [zero_pow hk,zero_add]
  linarith

theorem small (ht : 40000 ≤ log Z) {ε : ℝ} (he : 0 < ε)
    (hP : ε*Z / log Z ≤ (P.card:ℝ))
    (hI : ∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ lowLimit Z) :
    ∑ x ∈ I, envelope P Q k η x ≤ 4 * (250000/ε + 2) := by
  have h1 : 1 ≤ lowLimit Z := one_le_exp_iff.mpr (by linarith)
  have hs : lowLimit Z ^ 2 ≤ Z := by
    rw [lowLimit,sq,← exp_add]
    rw [← Real.log_le_log_iff (Real.exp_pos _) (zero_lt_one.trans u.hz),Real.log_exp]; linarith
  have hk := u.draws
  have hm := u.mp
  have hz : lowLimit Z ≤ Z := by nlinarith
  refine u.count h1 (hz.trans (le_self_pow₀ u.hz.le (by omega))) le_rfl
    (Or.inr hs) hI (fun A ha => ?_)
  exact le_trans (sum_le_sum (fun x _ => pow_le_pow_of_le_one (bias_nn _ x) (bias_le _ x)
    (show 2 ≤ k by omega))) (low_bias u.hz ht u.primes he hP ha)

end Smooth

end PowerClasses
