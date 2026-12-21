module

public import FormPrimes.Power.CoverErrors

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Screening
open Real Draws
variable {κ : Type} {D Q W J k l a h t e M : ℕ} {P E : Finset ℕ}
  {F Z B σ C : ℝ} {R : Screening κ D}

def glitches (R : Screening κ D) (P E : Finset ℕ) (Q k J a h t : ℕ) :=
  R.keys.biUnion fun x => (Icc 1 (4*J)).biUnion fun i =>
    (E.filter fun e => a ≤ errorPart e t).biUnion fun e =>
      (slice P k Q h).filter fun v => e ∣ ((R.row x i).value (result v)).natAbs

def cleanLeads (R : Screening κ D) (E : Finset ℕ) (t J : ℕ) :=
  ∀ x ∈ R.keys, ∀ i ∈ Icc 1 (4*J), ∀ e ∈ E, ∃ s, (R.row x i).lead = t*s ∧ e.Coprime s

structure ErrorData (R : Screening κ D) (P E : Finset ℕ) (Q k J a t M : ℕ)
    (σ : ℝ) : Prop where
  indices : 4*J ≤ R.H
  positive : ∀ e ∈ E, 0 < e
  clean : ∀ e ∈ E, e.Coprime Q
  disjoint : ∀ e ∈ E, ∀ p ∈ P, Nat.Coprime p e
  lead : R.cleanLeads E t J
  loss : R.keys.card * (4*(J:ℝ) * (E.card*σ)) ≤ exp (-512*√R.t)/4
  cover : ResidualCover E t M a (R.cutoff (4*J)) ∧
    (a ≤ R.cutoff (4*J) ∨ log a ≤ R.t/(R.cutoff (4*J):ℝ)^2)

private theorem union_bound {α β : Type} [DecidableEq β] {A : Finset α} {f : α → Finset β} {z : ℝ}
    (h : ∀ x ∈ A, ((f x).card:ℝ) ≤ z) : ((A.biUnion f).card:ℝ) ≤ A.card*z := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul])


private theorem union_three {α β : Type} [DecidableEq β] (A : Finset α) (J : ℕ) (E : Finset ℕ)
    (G : ℕ → Prop) [DecidablePred G] (f : α → ℕ → ℕ → Finset β) (z : ℝ) (hz : 0 ≤ z)
    (h : ∀ x ∈ A, ∀ i ∈ Icc 1 (4*J), ∀ e ∈ E, G e → ((f x i e).card:ℝ) ≤ z) :
    ((A.biUnion fun x => (Icc 1 (4*J)).biUnion fun i =>
      (E.filter G).biUnion (f x i)).card:ℝ) ≤ A.card * (4*J * (E.card*z)) := by
  refine union_bound (A:=A) (z:=4*(J:ℝ) * (E.card*z)) ?_
  intro x hx
  have hi : (4:ℝ)*J = (↑(Icc 1 (4*J)).card : ℝ) := by simp
  rw [hi]
  refine union_bound (A:=Icc 1 (4*J)) (z:=E.card*z) ?_
  intro i hi
  refine (union_bound (A:=E.filter G) (f:=f x i) (z:=z) ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) hz)
  intro e he
  exact h x hx i hi e (mem_filter.mp he).1 (mem_filter.mp he).2

theorem glitch_bound (u : Law (slice P k Q h) result Q F B)
    (w : R.Conditions (slice P k Q h) result Q W F B)
    (G : ErrorBound P Q k l a D h F Z B σ C) (H : R.ErrorData P E Q k J a t M σ) :
    ((R.glitches P E Q k J a h t).card:ℝ) ≤ ((R.pool (slice P k Q h) result).card:ℝ)/2 := by
  let T := slice P k Q h
  unfold glitches
  refine (union_three R.keys J E (fun e => a ≤ errorPart e t)
    (fun x i e => T.filter fun v => e ∣ ((R.row x i).value (result v)).natAbs)
    (σ*T.card) (mul_nonneg G.small (Nat.cast_nonneg _)) ?_).trans ?_
  · intro x hx i hi e he ha
    exact G.test u _ (H.positive _ he) (H.clean _ he) (H.disjoint _ he)
      (H.lead x hx i hi e he) ha
  · refine le_trans ?_ (div_le_div_of_nonneg_right (lower u w) (by norm_num))
    change _ ≤ exp _ / 2 * (T.card:ℝ)/2
    convert mul_le_mul_of_nonneg_right H.loss (Nat.cast_nonneg (α:=ℝ) T.card) using 1 <;> ring

end Modular.Screening
end PowerClasses
