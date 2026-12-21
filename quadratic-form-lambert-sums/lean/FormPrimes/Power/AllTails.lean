module

public import FormPrimes.Power.TailBudget

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Screening
variable {κ ι : Type} {D Q W r J : ℕ} {T : Finset ι} {y : ι → ℕ} {B F C : ℝ}
  {R : Screening κ D} {x : κ} {P : κ → ℕ → Prop}

def failures (R : Screening κ D) (T : Finset ι) (y : ι → ℕ) (P : κ → ℕ → Prop) :=
  R.keys.biUnion fun x => (Icc 1 R.H).biUnion fun i => R.lost T y P x i

theorem ok {v : ι} (hv : v ∈ R.pool T y) (h : v ∉ R.failures T y P)
    (hx : x ∈ R.keys) {i : ℕ} (hi : i ∈ Icc 1 R.H) (hp : P x i) :
    (((R.row x i).value (y v)).natAbs.divisors.card:ℝ) ≤ (5/4:ℝ)^i :=
  le_of_not_gt fun he => h (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr
    ⟨i,hi,mem_filter.mpr ⟨hv,hp,he⟩⟩⟩)

variable (u : Law T y Q F B) (h : R.Conditions T y Q W F B)
    (G : R.TailData T y Q W J r P B C)
include u h G

theorem all_tails : ((R.failures T y P).card:ℝ) ≤ ((R.pool T y).card:ℝ)/4 := by
  have h₁ (x : κ) (hx : x ∈ R.keys) :
      (((Icc 1 R.H).biUnion (R.lost T y P x)).card:ℝ) ≤ ((R.pool T y).card:ℝ)/(4*R.L) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (fun i hi => lost_at u h G hx hi)).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) (scale_sum _)
  unfold failures
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum h₁).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hk : R.keys.card ≤ R.L := by
    have hd := R.pos
    exact (Nat.le_mul_of_pos_right _ (show 0 < 2*D by omega)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans R.enough)
  have hl : 0 < (R.L:ℝ) := by exact_mod_cast R.large
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)).trans_eq ?_
  field_simp

theorem choose {E : Finset ι} (he : (E.card:ℝ) ≤ ((R.pool T y).card:ℝ)/2) :
    ∃ v ∈ T, R.survives (y v) ∧ v ∉ E ∧
      ∀ x ∈ R.keys, ∀ i ∈ Icc 1 R.H, P x i →
      (((R.row x i).value (y v)).natAbs.divisors.card:ℝ) ≤ (5/4:ℝ)^i := by
  have hn : 0 < ((R.pool T y).card:ℝ) := by exact_mod_cast card_pos.mpr (populated u h)
  have hs : ¬ R.pool T y ⊆ R.failures T y P ∪ E := by
    intro hs
    have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le ..))
    rw [Nat.cast_add] at hh
    linarith [all_tails u h G]
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hs
  have hq := not_or.mp (mt mem_union.mpr hv')
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,hq.2,fun _ hx _ hi hp =>
    ok hv hq.1 hx hi hp⟩

end Modular.Screening

end PowerClasses
