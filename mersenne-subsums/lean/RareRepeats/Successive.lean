module

public import RareRepeats.Approximate

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open Filter Topology

def W := ∑' i, w i

theorem W_eq : W = R 0 := by
  rw [W,← conv.sum_add_tsum_nat_add 1]
  simp [w,R]

def Stays (a : ℕ → Bool) (h : ℕ) (r : ℝ) :=
  ∀ t, h ≤ t → Live t (r - cost (digit a) h t)

namespace Stays
variable {a : ℕ → Bool} {h : ℕ} {r : ℝ}

theorem eq (ha : Stays a h r) : subsum a = r + partialSum a h := by
  have ht : Tendsto (partialSum a) atTop (𝓝 (subsum a)) :=
    (summ a).hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  have hv : Tendsto (fun t => r+partialSum a h - partialSum a t) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ rzero
    · filter_upwards [eventually_ge_atTop h] with t ht
      rw [←cost_prefix,←cost_prefix, cost_join _ (Nat.zero_le h) ht]
      linarith [(ha t ht).1]
    · filter_upwards [eventually_ge_atTop h] with t ht
      rw [←cost_prefix,←cost_prefix, cost_join _ (Nat.zero_le h) ht]
      linarith [(ha t ht).2]
  have := tendsto_nhds_unique (tendsto_const_nhds.sub ht) hv
  linarith

theorem omitted (ha : Stays a h r) (hw : Irrational W) (hr : Rational r) (T : ℕ) :
    ∃ m ≥ T, a (m+1) = false := by
  by_contra! hx
  have ht : subsum a = partialSum a T + R T := by
    unfold subsum
    rw [←(summ a).sum_add_tsum_nat_add (T+1)]
    apply congrArg (partialSum a T + ·)
    refine tsum_congr fun i => ?_
    have he : a (i+(T+1)) = true := by simpa [Nat.add_assoc] using hx (i+T) (by omega)
    simp [digit,he]
  have hu : W = r + partialSum a h - partialSum a T + partialSum (fun _ => true) T := by
    have hc := cost_prefix (fun _ => true) T
    have he : digit (fun _ => true) = w := by ext;simp [digit]
    rw [he,cost_w (Nat.zero_le _)] at hc
    rw [W_eq]
    linarith [ha.eq]
  exact ((hu.symm ▸ (((hr.add (odd_prefix a h).rational).sub (odd_prefix a T).rational).add
    (odd_prefix (fun _ => true) T).rational)) : Rational W).not_irrational hw

theorem endless (ha : Stays a h r) : Endless a := by
  unfold Endless
  by_contra! he
  obtain ⟨l,hl⟩ := he
  have hu := ended (b:=a) (h:=h+l) fun i hi => by simpa using hl i (by omega)
  have hc := cost_join (digit a) (Nat.zero_le h) (show h ≤ h+l by omega)
  rw [cost_prefix,cost_prefix] at hc
  linarith [ha.eq,(ha _ (show h ≤ h+l by omega)).1]
end Stays
end RareRepeats
