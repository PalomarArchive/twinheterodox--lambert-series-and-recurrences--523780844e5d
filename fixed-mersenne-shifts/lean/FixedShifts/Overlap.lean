module
public import FixedShifts.Words

@[expose] public section
noncomputable section
namespace FixedShifts.Words
open Finset
open scoped Classical

variable (W : Word) (z : ℝ)

theorem triple (a b : ℕ) (hab : a ≠ b) :
    part W z (a,0) + part W z (a,1) + part W z (b,0) ≤ score W z := by
  have h := (finite W z).sum_le_tsum {(a,0),(a,1),(b,0)} fun p _ => (bounds _ _ p).1
  simpa [hab,score,add_assoc] using h

theorem double_step {b : ℝ} (hb : b ≤ beta/2)
    (hh : 1+b ≤ score W z) (hl : score W (2*z) ≤ b) : False := by
  have h := triple (flip W) z 0 1 (by decide)
  have h' := (triple W (2*z) 1 3 (by decide)).trans hl
  have htot := flip_add W z
  have he : 2*z/4 = z/2 := by ring
  norm_num [part,cap,unitAt,flip,he] at h h'
  by_cases h₁ : W z 1 <;> by_cases h₂ : W z 2 <;> by_cases h₃ : W (z/2) 1 <;>
    simp [h₁,h₂,h₃] at h h' <;> linarith [beta_lt]

theorem row_power (a : ℕ) {b : ℝ} (h : score W (z/(↑a+1)) ≤ b) :
    row W z a ≤ b^(a+1) := by
  let v := z/(↑a+1)
  have hp := (lower _ _).trans h
  have hv : row W v 0 ≤ b := (single W v 0).trans h
  rw [pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (pow_nonneg hp a))
  unfold row
  rw [← tsum_mul_left]
  apply (rows _ _ _).tsum_le_tsum _ ((rows _ _ _).mul_left _)
  intro j
  have hu : part W v (0,j) ≤ b := le_trans
    ((rows W v 0).le_tsum j (fun _ _ => (bounds _ _ _).1)) hv
  have he : part W z (a,j) = part W v (0,j)^(a+1) := by
    by_cases ht : W v (j+1)
    · simp [part,cap,unitAt,ht,show z/(↑a+1)=v from rfl,mul_comm (a+1),pow_mul]
    · simp [part,ht,show z/(↑a+1)=v from rfl]
  rw [he,pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bounds _ _ _).1 hu _) (bounds _ _ _).1

theorem top_impossible {b : ℝ} (hb : 0 < b) (hu : b ≤ beta/2)
    (he : ∀ j, ¬ W z j) (ht : score W z = b)
    (hv : ∀ a : ℕ, score W (z/(↑a+1)) ≤ b) : False := by
  have hl : b < 1/2 := by linarith [beta_lt]
  have hs := (hasSum_geometric_of_lt_one hb.le (by linarith : b < 1)).mul_right (b^2)
  have hd := tail W z he
  have h := hd.summable.tsum_le_tsum (fun a => (row_power W z (a+1) (hv (a+1))).trans
    (by rw [show a+1+1=a+2 by omega,pow_add] : b^(a+1+1) ≤ b^a * b^2)) hs.summable
  rw [hd.tsum_eq,hs.tsum_eq,ht,inv_mul_eq_div] at h
  have hh := (le_div_iff₀ (by linarith : 0 < 1-b)).mp h
  nlinarith

def site (v z : ℝ) : Prop := ∃ a l : ℕ, z = 2^l * v / (↑a+1)

theorem twice {v : ℝ} (h : site v z) : site v (2*z) := by
  obtain ⟨a,l,rfl⟩ := h
  exact ⟨a,l+1,by rw [pow_succ]; ring⟩

theorem compare {v b : ℝ} (hv : 1 < v) (ht : v < 2)
    (hb : 0 < b) (hu : b ≤ beta/2)
    (he : ∀ w, 1 ≤ w → ∀ j, ¬ W w j)
    (hy : score W v = b)
    (hc : ∀ w, site v w → w < 2 → score W w ≤ b ∨ 1+b ≤ score W w) : False := by
  have down (l : ℕ) (w : ℝ) (hs : site v w) (hw : w < 2) (hl : 1 ≤ 2^l*w) :
      score W w ≤ b := by
    induction l generalizing w with
    | zero =>
      simp only [pow_zero,one_mul] at hl
      exact (hc w hs hw).resolve_right fun h => by
        linarith [high_cap W w (he w hl),beta_lt]
    | succ l ih =>
      rcases hc w hs hw with h|h
      · exact h
      have ht' : w < 1 := lt_of_not_ge fun hg => by
        linarith [high_cap W w (he w hg),beta_lt]
      exact (double_step W w hu h (ih (2*w) (twice w hs) (by linarith)
        (by rwa [pow_succ,mul_assoc] at hl))).elim
  apply top_impossible W v hb hu (he v hv.le) hy
  intro a
  have hp : (0:ℝ) < ↑a+1 := by positivity
  have hw : v/(↑a+1) < 2 := (div_lt_iff₀ hp).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have ha : (↑a:ℝ)+1 ≤ 2^(a+1) := by exact_mod_cast (Nat.lt_two_pow_self (n:=a+1)).le
  refine down (a+1) _ ⟨a,0,by simp⟩ hw ?_
  rw [← mul_div_assoc,le_div_iff₀ hp,one_mul]
  exact ha.trans (le_mul_of_one_le_right (by positivity) hv.le)

end FixedShifts.Words
