module

public import PrimePowersLambert.Geometric

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset Filter

theorem skip (f : ℕ → ℝ) (m n : ℕ) (h : m ≤ n) (he : ∀ k, 0 < k → k ≤ m → f k = 0) :
    ∑ i ∈ range n, f (i+1) = ∑ k ∈ Ioc m n, f k := by
  rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s := range m)
    (fun i hi => he (i+1) (by omega) (mem_range.mp hi)),zero_add,sum_Ico_add',Ico_add_one_add_one_eq_Ioc]

theorem contradiction_at {g D A U x R S} (h : Plan g D A U x S)
    (hu : U < R) (hl : 16*g < R) (hR : 10 ≤ R) {J c} (hc : Regular D J c)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2)
    (ha : r^(12*g) * (∑ p ∈ primes c U R, (1:ℝ)/p) ≤ 1)
    (hs : (12:ℝ)^g * J * (24+4*g)*r^(4*g) ≤ 1/1000)
    (hwhole : ∀ n, whole (tail r c n))
    (hsep : ∀ y : ℕ, ∀ α : ℝ, ∀ z : ℕ → ℤ, 1/100 ≤
        mean (R^16) (fun i => |total (primes c U R) (block g A S r c y (U^2)) i - α - z i|)) :
    False := by
  let f := signed S A U x R r c
  let T := fun j => ∑ k ∈ Ioc (4*g) (16*g), layer S A U x R r c j k
  let F := fun j n => ∑ k ∈ Ioc (4*g) n, f j k
  choose z hz using integral_difference h hu hl hc r hr (by linarith) hwhole
  have hall : ∀ᶠ n in atTop, ∀ j ∈ range (R^16), |F j n - F 0 n - z j| < 1/1000 := by
    rw [eventually_all_finset]
    intro j _
    filter_upwards [eventually_ge_atTop (4*g),
      Metric.tendsto_nhds.mp (hz j).tendsto_sum_nat (1/1000) (by norm_num)] with n hn he
    rw [Real.dist_eq,sum_sub_distrib,
      skip (f j) (4*g) n hn (early_zero h hu hl r c j),
      skip (f 0) (4*g) n hn (early_zero h hu hl r c 0)] at he
    exact he
  obtain ⟨n,hn,hh⟩ := ((eventually_ge_atTop (16*g)).and hall).exists
  have h₁ := (error_sum h hu hl hR hc r hr hr' ha n hn).trans hs
  have h₂ := hsep (x+U^2*R^16) (F 0 n) z
  simp_rw [truncation] at h₂
  have h₃ : 1/100 ≤ mean (R^16) (fun j => |F j n-T j| + 1/1000) := by
    refine h₂.trans (mean_le _ (fun j hj => ?_))
    have hh' := hh j (mem_range.mpr hj)
    change |T j - F 0 n - z j| ≤ _
    rw [show T j - F 0 n - z j = -(F j n-T j)+(F j n-F 0 n-z j) by ring]
    apply (abs_add_le ..).trans
    rw [abs_neg]
    exact add_le_add le_rfl hh'.le
  rw [mean_add,mean_const (pow_pos (by omega : 0 < R) _)] at h₃
  change mean (R^16) (fun j => |F j n - T j|) ≤ 1/1000 at h₁
  linarith

end PrimePowersLambert
