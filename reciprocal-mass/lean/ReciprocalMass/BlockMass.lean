module
public import ReciprocalMass.Partition

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
namespace Example

def acc (K : ℕ) : ℝ := ∑ d ∈ below (exp K), 1/(d:ℝ)

theorem summable_error (k : ℕ) :
    2 / exp k ≤ -(4 / exp ↑(k+1)) - -(4 / exp k) := by
  rw [Nat.cast_succ,exp_add]
  have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  field_simp
  linarith

theorem harmonic_approx {K : ℕ} (hK : 3 ≤ K) :
    |acc K - (log K - log 3)| ≤ 5 := by
  let v := ∑ k ∈ Ico 3 K, (1:ℝ)/k
  have ht := sum_inv (by decide : 0 < 3) hK
  norm_num only [Nat.cast_ofNat] at ht
  have hp : |v - (log K - log 3)| ≤ 1 := by dsimp [v]; rw [abs_le]; constructor <;> linarith
  have herr : |acc K - v| ≤ 4 := by
    unfold acc v
    rw [sum_rows _ hK,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ Ico 3 K, (-(4 / exp ↑(k+1)) - -(4 / exp k)) :=
        sum_le_sum fun k hk => (zeroth k (by have := (mem_Ico.mp hk).1; omega)).trans (summable_error k)
      _ = -(4/exp K) - -(4/exp ↑(3:ℕ)) := sum_Ico_sub (fun n : ℕ => -(4 / exp n)) hK
      _ ≤ 4 := by
        have ha : 4 / exp ↑(3:ℕ) ≤ 4 := div_le_self (by norm_num) (one_le_exp (by positivity))
        linarith [show 0 < 4 / exp K by positivity]
  exact (abs_sub_le _ v _).trans (by linarith)

end Example

open Example in
theorem block_mass : ∀ᶠ x : ℝ in atTop, |mass logBlocks x - log (log x)| ≤ 10 := by
  filter_upwards [eventually_ge_atTop (exp 3)] with x hx
  have hx' : 1 ≤ x := (one_le_exp (by norm_num)).trans hx
  have h := (le_log_iff_exp_le (zero_lt_one.trans_le hx')).mpr hx
  let K := ⌊log x⌋₊
  have hK : 3 ≤ K := Nat.le_floor (by norm_num; exact h)
  have hk : 3 ≤ (K:ℝ) := by exact_mod_cast hK
  have hlo : (K:ℝ) ≤ log x := Nat.floor_le (by linarith)
  have hhi : log x < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have h₀ : acc K ≤ mass logBlocks x :=
    sum_le_sum_of_subset_of_nonneg (sandwich hx').1 fun _ _ _ => by positivity
  have h₁ : mass logBlocks x ≤ acc (K+1) :=
    sum_le_sum_of_subset_of_nonneg (sandwich hx').2 fun _ _ _ => by positivity
  have h₂ := abs_le.mp (harmonic_approx hK)
  have h₃ := abs_le.mp (harmonic_approx (by omega : 3 ≤ K+1))
  rw [Nat.cast_succ] at h₃
  have h₄ := log_gap (show 0 < (K:ℝ) by linarith) (show 0 < (K:ℝ)+1 by linarith)
  rw [add_sub_cancel_left] at h₄
  rw [abs_le]
  have hu : 1 / (K:ℝ) ≤ 1 := div_le_self zero_le_one (by linarith)
  constructor <;> linarith [log_le_log (by linarith) hlo,log_le_log (by linarith) hhi.le,
    log_nonneg (by norm_num : (1:ℝ) ≤ 3),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

end ReciprocalMass
