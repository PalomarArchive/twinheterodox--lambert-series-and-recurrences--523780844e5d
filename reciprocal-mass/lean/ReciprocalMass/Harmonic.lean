module
public import ReciprocalMass.Ranges

@[expose] public section
noncomputable section
namespace ReciprocalMass.Example
open Finset Real

theorem log_gap {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    log v - log u ≤ (v-u)/u := by
  rw [← log_div hv.ne' hu.ne',sub_div,div_self hu.ne']
  exact log_le_sub_one_of_pos (by positivity)

theorem step (n : ℕ) (hn : 0 < n) :
    log ↑(n+1) - log ↑n ≤ 1/(n:ℝ) ∧
    1/(n:ℝ) ≤ log ↑(n+1) - log ↑n + (1/(n:ℝ) - 1/↑(n+1)) := by
  have h₁ := log_gap (show 0 < (n:ℝ) by positivity) (show 0 < (↑(n+1):ℝ) by positivity)
  have h₂ := log_gap (show 0 < (↑(n+1):ℝ) by positivity) (show 0 < (n:ℝ) by positivity)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left] at h₁
  rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)-(n+1) = -1 by ring,neg_div] at h₂
  rw [Nat.cast_add,Nat.cast_one]
  exact ⟨h₁,by linarith⟩

theorem sum_inv {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    log b - log a ≤ ∑ m ∈ Ico a b, (1:ℝ)/m ∧
    ∑ m ∈ Ico a b, (1:ℝ)/m ≤ log b - log a + 1/a := by
  have h := sum_Ico_sub (fun n : ℕ => log n) hab
  have i := sum_Ico_sub (fun n : ℕ => -(1/(n:ℝ))) hab
  constructor
  · rw [← h]
    exact sum_le_sum fun n hn => (step n (ha.trans_le (mem_Ico.mp hn).1)).1
  calc
    _ ≤ ∑ m ∈ Ico a b, (log ↑(m+1) - log ↑m + (-(1/↑(m+1):ℝ) - -(1/(m:ℝ)))) := by
      apply sum_le_sum
      intro n hn
      linarith [(step n (ha.trans_le (mem_Ico.mp hn).1)).2]
    _ ≤ _ := by rw [sum_add_distrib,h,i]; linarith [show (0:ℝ) ≤ 1/b by positivity]

theorem log_ceil {x : ℝ} (hx : 0 < x) :
    log x ≤ log ⌈x⌉₊ ∧ log ⌈x⌉₊ ≤ log x + 1/x := by
  have hc := Nat.le_ceil x
  refine ⟨log_le_log hx hc, ?_⟩
  have h := log_gap hx (hx.trans_le hc)
  have hi : ((⌈x⌉₊:ℝ) - x)/x ≤ 1/x :=
    div_le_div_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hx.le]) hx.le
  linarith

theorem sum_ceil {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    |(∑ m ∈ Ico ⌈x⌉₊ ⌈y⌉₊, (1:ℝ)/m) - (log y - log x)| ≤ 2 / x := by
  have hy := hx.trans_le h
  have H := sum_inv (Nat.ceil_pos.mpr hx) (Nat.ceil_mono h)
  rw [abs_le,show 2/x = 1/x + 1/x by ring]
  have ht := one_div_le_one_div_of_le hx (Nat.le_ceil x)
  have hu := one_div_le_one_div_of_le hx h
  constructor <;> linarith [log_ceil hx,log_ceil hy,show 0 < 1/x by positivity]

def row (k : ℕ) := slice k (exp (k+1))

theorem zeroth (k : ℕ) (hk : 0 < k) :
    |(∑ d ∈ row k, (1:ℝ)/d) - 1/k| ≤ 2 / exp k := by
  have hp : 0 < (k:ℝ) := by positivity
  have h := sum_ceil (show 0 < exp k / k by positivity)
    (show exp k / k ≤ exp (k+1) / k by gcongr; linarith)
  rw [log_div (exp_pos _).ne' hp.ne',log_div (exp_pos _).ne' hp.ne',
    log_exp,log_exp,show (k:ℝ)+1-log k-(k-log k) = 1 by ring] at h
  rw [row,slice,sum_image (mul_right_injective₀ hk.ne').injOn]
  simp_rw [Nat.cast_mul,show ∀ m : ℕ, 1 / ((k:ℝ) * m) = 1/(m:ℝ) / k by
    intro m; rw [div_div, mul_comm]]
  rw [← Finset.sum_div,← sub_div,abs_div,abs_of_pos hp]
  apply (div_le_div_of_nonneg_right h hp.le).trans
  exact le_of_eq (by field_simp)

end ReciprocalMass.Example
