module

public import ReciprocalMass.Replace

@[expose] public section
noncomputable section
namespace ReciprocalMass.Record
open Finset Real Filter
open scoped Classical Topology

variable {a : ℕ → ℤ} (r : Record a) {m : ℕ}

def first (m j : ℕ) := r.t-m+j
def second (m i j : ℕ) := replace r.p (r.first m j) (r.lift i-m+j)

theorem large_t (hm : 6*m < r.P) : m < r.t := by have := r.P_le; omega

theorem large_A (hm : 6*m < r.P) : m < r.A := by have := r.midpoint; omega

theorem large_lift (hm : 6*m < r.P) (i : ℕ) : m < r.lift i :=
  (r.large_A hm).trans_le (Nat.le_add_right ..)

theorem first_pos (hm : 6*m < r.P) (j : ℕ) : 0 < r.first m j := by
  have := r.large_t hm
  unfold first
  omega

theorem second_pos (hm : 6*m < r.P) (i j : ℕ) : 0 < r.second m i j :=
  replace_pos _ _ (r.first_pos hm _)

theorem near_eq (hm : 6*m < r.P) (i j : ℕ) (hj : j ≠ m) (hs : 3*j < 3*m+r.P) :
    r.first m j = r.second m i j := by
  have ht := r.large_t hm
  have hu := r.large_lift hm i
  have ha := r.large_A hm
  have hb := r.midpoint
  have mid : r.first m j + m = r.t+j := by unfold first; omega
  have mid' : r.lift i-m+j+m = r.lift i+j := by omega
  have mid'' : r.A-m+j+m = r.A+j := by omega
  have ht' : r.t ≡ 0 [MOD r.P] := Nat.modEq_zero_iff_dvd.mpr r.P_dvd
  have he : r.first m j ≡ r.lift i-m+j [MOD r.B] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl m)
    rw [mid,mid']
    exact (((ht'.of_dvd (by rw [r.P_mul]; exact dvd_mul_right ..)).trans
      (Nat.modEq_zero_iff_dvd.mpr (r.lift_B i)).symm).add_right j)
  have hf : ¬ r.P ∣ r.first m j := by
    intro h
    have h₁ := (Nat.modEq_zero_iff_dvd.mpr h).add_right m
    rw [mid,zero_add] at h₁
    have h₂ := ht'.add_right j
    rw [zero_add] at h₂
    exact hj ((h₂.symm.trans h₁).eq_of_lt_of_lt (by omega) (by omega))
  have hg : ¬ r.P ∣ r.lift i-m+j := by
    have h₁ : r.lift i-m+j ≡ r.A-m+j [MOD r.P] := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl m)
      rw [mid',mid'']
      exact (r.lift_mod i).add_right _
    rw [h₁.dvd_iff (dvd_refl _)]
    intro h
    have := Nat.le_of_dvd (by omega : 0 < r.A-m+j) h
    omega
  rw [r.P_eq] at hf hg
  have hh := part_congr r.prime (r.first_pos hm j) (by omega : 0 < r.lift i-m+j) he hf hg
  unfold second replace
  rw [← hh,Nat.div_mul_cancel (part_dvd ..)]

/-- Control of the new prime power at positions outside the agreement interval. -/
def Good (i J : ℕ) : Prop :=
  ∀ s ≤ J, r.P ≤ 3*s → part r.p (r.lift i+s) ≤ 8*r.P*(s+1)^2

theorem first_size (s : ℕ) (hs : r.P ≤ 3*s) : ((r.t+s:ℕ):ℝ) ≤ exp (22*s) := by
  have ht : 0 < (r.t:ℝ) := by exact_mod_cast r.pos
  have h : 1 ≤ (r.t:ℝ) := by exact_mod_cast r.pos
  have he : log r.t ≤ 7*(r.P:ℝ) := r.bound
  have hp : (r.P:ℝ) ≤ 3*s := by exact_mod_cast hs
  rw [Nat.cast_add]
  calc
    _ ≤ (r.t:ℝ)*(s+1) := by nlinarith
    _ ≤ exp (21*s) * exp s := mul_le_mul ((log_le_iff_le_exp ht).mp (by linarith))
      (add_one_le_exp _) (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem lift_size {i J s : ℕ} (hg : r.Good i J) (hs : r.P ≤ 3*s) (hj : s ≤ J) :
    (part r.p (r.lift i+s):ℝ) ≤ exp (26*s) := by
  have hp : (r.P:ℝ) ≤ 3*s := by exact_mod_cast hs
  calc
    _ ≤ (8:ℝ)*r.P*(s+1)^2 := by exact_mod_cast hg s hj hs
    _ ≤ exp (24*s) * exp (s:ℝ)^2 := mul_le_mul
      (by linarith [add_one_le_exp (24*(s:ℝ))])
      (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _) (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_nat_mul,← exp_add]; congr 1; push_cast; ring

theorem matched {i J : ℕ} (hm : 6*m < r.P) (hg : r.Good i J) :
    Matched r m J (r.first m) (r.second m i) := by
  have ht := r.large_t hm
  have hu := r.large_lift hm i
  refine ⟨Nat.sub_add_cancel ht.le,?_,fun j _ _ hj hs => r.near_eq hm i j hj hs,?_⟩
  · unfold second first
    rw [Nat.sub_add_cancel ht.le,Nat.sub_add_cancel hu.le,r.center_lift]
  intro j _ hj hs
  let s := j-m
  have hs' : r.P ≤ 3*s := by unfold s; omega
  have h₁ : r.first m j = r.t+s := by unfold first s; omega
  have h₂ : r.lift i-m+j = r.lift i+s := by unfold s; omega
  have h : 0 ≤ (s:ℝ) := by positivity
  have hf := r.first_size s hs'
  constructor
  · rw [h₁]
    exact hf.trans (exp_le_exp.mpr (show 22*s ≤ 60*(s:ℝ) by linarith))
  unfold second replace
  rw [h₁,h₂,Nat.cast_mul]
  refine le_trans (mul_le_mul (le_trans ?_ hf) (r.lift_size hg hs' (by unfold s; omega))
    (by positivity) (exp_pos _).le) ?_
  · exact_mod_cast Nat.div_le_self _ _
  · rw [← exp_add]
    exact exp_le_exp.mpr (show 22*s+26*(s:ℝ) ≤ 60*s by linarith)

end ReciprocalMass.Record
