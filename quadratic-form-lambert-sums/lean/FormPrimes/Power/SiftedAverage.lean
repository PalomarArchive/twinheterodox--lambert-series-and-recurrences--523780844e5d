module

public import FormPrimes.Power.Omit

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Modular UnitsPower Real
open Sieve (Closed harmonic weight lift_cost)
namespace Law
variable {ι : Type} {T : Finset ι} {y : ι → ℕ} {Q D : ℕ} {F B t C a : ℝ}
  (u : Law T y Q F B) {A : Rules} {S E U : Finset ℕ}

theorem sum_tolls (h : Closed E) (hp : ∀ p ∈ U, Nat.Prime p)
    (he : ∀ d ∈ E, d.primeFactors ⊆ U) (ha : 1 ≤ a) (hc : 0 ≤ C)
    (hw : ∀ f : ℕ, 0 < f →
      ∑ m ∈ f.divisors, (weight a m / m) / √(↑(f/m:ℕ):ℝ) ≤ C/(f:ℝ)^(1/4:ℝ))
    (I : Finset Tone) (hI : ∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ F) :
    ∑ d ∈ E, ∑ x ∈ I, weight a d / d * toll d x.level * u.bound x ≤
    C * exp ((a+1)*harmonic U) * B := by
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.total _ hI) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (toll_sum h hp he ha (hw x.level x.pos))
    (u.nn x)).trans_eq (by ring)

/-- A single constant covers any divisor-closed set of moduli, any target
unit power test at each modulus and any admissible prime restrictions. -/
def LiftBound (D : ℕ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ f : ℕ, 0 < f →
    ∑ m ∈ f.divisors, (weight (8*D) m / m) / √(↑(f/m:ℕ):ℝ) ≤ C/(f:ℝ)^(1/4:ℝ)

theorem exists_lift (hD : 0 < D) : ∃ C, LiftBound D C :=
  lift_cost (by exact_mod_cast (show 1 ≤ 8*D by omega) : (1:ℝ) ≤ 8*D)

include u

theorem average (h : Legal A S 1 t) (ht : 1 ≤ t) (hD : 0 < D) (hc : LiftBound D C)
    (hy : ∀ v ∈ T, (y v).Coprime (packet S)) (hq : (packet S).Coprime Q)
    (hh : Closed E) (hp : ∀ p ∈ U, Nat.Prime p) (he : ∀ d ∈ E, d.primeFactors ⊆ U)
    (hg : ∀ d ∈ E, d.Coprime Q) (hr : ∀ d ∈ E, d*exp (4096*t) ≤ F)
    (g : ℕ → ι → ℝ)
    (hf : ∀ d ∈ E, ∀ [NeZero d], ∃ a : ZMod d, ∀ v ∈ T,
      g d v ≤ mark ((y v:ZMod d) ∈ fiber D a)) :
    ∑ v ∈ T, (∑ d ∈ E, g d v) * allow A S (y v) ≤
      C * exp ((8*D+1)*harmonic U) * B * (2*vol A S*T.card) := by
  have hv := h.fit.vol_pos
  let w (d : ℕ) (x : Tone) := weight (8*D) d / d * toll d x.level * u.bound x
  have h' (d) (hd : d ∈ E) : ∃ I : Finset Tone,
      (∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ F) ∧
      ∑ v ∈ T, g d v * allow A S (y v) ≤ (∑ x ∈ I, w d x) * (2*vol A S*T.card) := by
    have : NeZero d := ⟨(hh.pos _ hd).ne'⟩
    obtain ⟨a,ha⟩ := hf d hd
    obtain ⟨I,hI,hi⟩ := u.reduced_test h ht hD a hy hq (hg d hd) (hr d hd)
    exact ⟨I,hI,(sum_le_sum fun v h => mul_le_mul_of_nonneg_right (ha v h) (mark_nn _)).trans hi⟩
  choose! I hI hi using h'
  let J := E.biUnion I
  have hJ (x) (hx : x ∈ J) : x.level.Coprime Q ∧ (x.level:ℝ) ≤ F := by
    obtain ⟨d,hd,hd'⟩ := mem_biUnion.mp hx
    exact hI d hd x hd'
  simp only [sum_mul]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (u.sum_tolls hh hp he (by exact_mod_cast (show 1 ≤ 8*D by omega) : (1:ℝ) ≤ 8*D)
      (zero_le_one.trans hc.1) hc.2 J hJ) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun d hd => (hi d hd).trans (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_biUnion_of_mem I hd) ?_) (by positivity))
  exact fun x _ _ => mul_nonneg (mul_nonneg (by unfold weight; positivity) (toll_nn ..)) (u.nn _)

end Law

end PowerClasses
