module

public import LambertVariation.Corridor

@[expose] public section
noncomputable section
namespace LambertVariation.Walk
open Finset Real Sieve
open scoped Classical

variable {S : Finset ℕ} {s g d v A B : ℕ} {y : ℝ} {D : Sample}

def band (D : Sample) (A B d : ℕ) (y : ℝ) :=
  (Icc 1 D.R).filter (fun v => D.W*v ≤ D.R ∧ exp (3*y) ≤ (v:ℝ) ∧ between A B d v)

theorem count_band (h : Narrow A B y) (hs : (band D A B d y).Nonempty) :
    ((band D A B d y).card:ℝ) ≤ 2*exp (-3*y)*((band D A B d y).min' hs:ℝ) := by
  let S := band D A B d y
  let m := S.min' hs
  have hm := (mem_filter.mp (min'_mem S hs)).2
  have hu : (S.card:ℝ) ≤ exp (-3*y)*m/(↑(1:ℕ):ℝ)+1 := by
    refine spacing (by decide : 0<1) (by positivity) ?_
    intro n hn k hk _
    have hh := h.diameter (mem_filter.mp hn).2.2.2 hm.2.2
    exact ⟨Nat.modEq_one,hh.trans (add_le_add_left (Nat.cast_le.mpr (min'_le S k hk)) _)⟩
  have hg : 1 ≤ exp (-3*y)*m := by
    rw [neg_mul,exp_neg,← div_eq_inv_mul,one_le_div (exp_pos _)]
    exact hm.2.1
  change (S.card:ℝ) ≤ 2*exp (-3*y)*m
  linarith

theorem one_divisor (hg : (D.a+s).gcd D.W = g) (hv : 0 < v) (hv' : D.W*v ≤ D.R) :
    ((D.pool.filter (fun n => v ∣ (n+s)/g)).card:ℝ) ≤ 2*((D.R:ℝ)/D.W)/v := by
  have hw := D.hw
  have h : 1 ≤ (D.R:ℝ)/(↑(D.W*v):ℝ) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hv')
  refine (spacing (Nat.mul_pos hw hv) (Nat.cast_nonneg D.R) ?_).trans ?_
  · intro n hn k hk _
    obtain ⟨hn,hv₁⟩ := mem_filter.mp hn
    obtain ⟨hk,hv₂⟩ := mem_filter.mp hk
    exact ⟨D.reduced_class hn hk hg hv₁ hv₂,
      (Nat.cast_le.mpr (D.mem.mp hn).1.le).trans (le_add_of_nonneg_left (by positivity))⟩
  · rw [Nat.cast_mul] at h ⊢
    rw [show 2*((D.R:ℝ)/D.W)/v=2*((D.R:ℝ)/(D.W*v)) by ring]
    linarith

def proper (D : Sample) (s g A B d : ℕ) (y : ℝ) (n : ℕ) :=
  ∃ v ∈ band D A B d y, v ∣ (n+s)/g

theorem internal (h : Margin D y) (hh : Narrow A B y)
    (hg : (D.a+s).gcd D.W = g) :
    D.Loss (proper D s g A B d y) (4*exp (-2*y)) := by
  let S := band D A B d y
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    have hm := (mem_Icc.mp (mem_filter.mp (min'_mem S hs)).1).1
    have hp : 0 < (m:ℝ) := by exact_mod_cast hm
    have hu (v) (hv : v ∈ S) : D.Loss (fun n => v ∣ (n+s)/g) (2*exp y/m) := by
      have hv' := mem_filter.mp hv
      rw [Sample.Loss,count_mark,Sample.base]
      refine (one_divisor hg (mem_Icc.mp hv'.1).1 hv'.2.1).trans ?_
      have ht : 1 ≤ vol D.A D.S*exp y := by
        simpa only [← exp_add,neg_add_cancel,exp_zero] using
          mul_le_mul_of_nonneg_right h.sieve (exp_pos y).le
      have hx : (m:ℝ) ≤ v := Nat.cast_le.mpr (min'_le S _ hv)
      refine (div_le_div_of_nonneg_left (by positivity) hp hx).trans ?_
      conv_rhs => rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hp.le
      convert mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*((D.R:ℝ)/D.W)) using 1 <;> ring
    refine (Sample.loss_list hu).weaken ?_
    have h1 : (S.card:ℝ) ≤ 2*exp (-3*y)*m := count_band hh hs
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [show -2*y= -3*y+y by ring,exp_add]
    field_simp;ring
  · have he : band D A B d y = ∅ := not_nonempty_iff_eq_empty.mp hs
    simp [Sample.Loss,proper,he,mark]
    exact mul_nonneg D.base_nn (by positivity)

end LambertVariation.Walk
