module
public import MersenneShifts.Counts

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

def gainFactor (s : ℕ) : ℝ := 1/((1-z s)*(1-4*z s))

theorem tiny_z {s : ℕ} (hs : 5 ≤ s) : z s ≤ 1/32 := by
  have h := za hs
  norm_num [z] at h
  exact h

theorem double_z (s : ℕ) : z (2*s) = z s ^ 2 := by
  rw [two_mul,z,z,pow_add,sq]

theorem prev_z {s : ℕ} (hs : 1 ≤ s) : z (s-1) = 2*z s := by
  have h := zs (s-1)
  rw [Nat.sub_add_cancel hs] at h
  linarith

theorem cutoff_z {s : ℕ} (hs : 5 ≤ s) : z (2*s-2) = 4*z s ^ 2 := by
  rw [show 2*s-2 = 2*(s-1) by omega, double_z, prev_z (by omega)]
  ring

theorem finer (n : ℕ) : tail n ≤ z n + 2 * (z n ^ 2 / 3) := by
  apply hasSum_le _ (tailSum n) ((geo n).add ((squares n).mul_left 2))
  intro i
  let j := i+(n+1)
  have h : z j ≤ 1/2 := zhalf (by unfold j; omega)
  change ordinary j ≤ z j + 2*z j^2
  rw [ord_eq (by unfold j; omega), div_le_iff₀ (by linarith : 0 < 1-z j)]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (z j))]

theorem four {s : ℕ} (hs : 5 ≤ s) :
    value s 4 = z s / (1-4*z s) ∧ value s 4 = ordinary s + 3 * gainFactor s * z s^2 := by
  have he := tiny_z hs
  have h1 : 0 < 1-z s := by linarith
  have h2 : 0 < 1-4*z s := by linarith
  have h3 : 0 < 1-z s*4 := by linarith
  rw [value,ite_eq_right (by norm_num : (4 : ℝ) ≠ 0),fraction (by linarith : 4*z s < 1)]
  refine ⟨rfl,?_⟩
  rw [ord_eq (by omega),gainFactor]
  field_simp
  ring

theorem factor_bounds {s : ℕ} (hs : 5 ≤ s) :
    1 + 5*z s ≤ gainFactor s ∧ gainFactor s ≤ 5/4 := by
  have hp := zp s
  have ht := tiny_z hs
  have h0 : 0 < (1-z s)*(1-4*z s) := mul_pos (by linarith) (by linarith)
  rw [gainFactor, le_div_iff₀ h0,div_le_iff₀ h0]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (z s))]
  · nlinarith

def piece (s : ℕ) := value s 4 + tail s - tail (2*s-2)
def excess (s : ℕ) := piece s + 2*z (2*s) - 2*z s
def width (s : ℕ) := ordinary (s-1) - 2*z s

theorem width_pos {s : ℕ} (hs : 5 ≤ s) : 0 ≤ width s := by
  have h := (ord_bounds (n := s-1) (by omega)).1
  rw [prev_z (by omega)] at h
  unfold width
  nlinarith

/-- The strict inequality pays for all competing changes after s. -/
theorem pinned {s : ℕ} (hs : 5 ≤ s) :
    ordinary s + (tail s + 3 * gainFactor s * (z s^2 / 3)) < piece s + 2 * z (2*s) := by
  have h := finer (2*s-2)
  rw [cutoff_z hs] at h
  have ht := tiny_z hs
  have hp := zp s
  have hcost := mul_le_mul_of_nonneg_right (factor_bounds hs).1 (sq_nonneg (z s))
  rw [piece,(four hs).2,double_z]
  linarith [mul_le_mul_of_nonneg_right ht (pow_pos hp 3).le, pow_pos hp 3]

theorem excess_bounds {s : ℕ} (hs : 5 ≤ s) :
    0 ≤ excess s ∧ excess s + width (2*s) ≤ width s := by
  have ht := tiny_z hs
  have hp := zp s
  constructor
  · have hg := mul_le_mul_of_nonneg_right (factor_bounds hs).1 (sq_nonneg (z s))
    unfold excess
    linarith [pinned hs, (ord_bounds (n := s) (by omega)).1,(tail_bounds s).1,
      sq_nonneg (z s), pow_pos hp 3]
  · have h4 : value s 4 ≤ z s + 5*z s^2 := by
      rw [(four hs).1, div_le_iff₀ (by linarith : 0 < 1-4*z s)]
      nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (z s))]
    have hm := (tail_bounds (2*s-1)).1
    have hn := (ord_bounds (n := s-1) (by omega)).1
    rw [prev_z (by omega), double_z] at hm
    rw [prev_z (by omega)] at hn
    unfold excess width piece
    have ha := tailStep (2*s-2)
    rw [show 2*s-2+1 = 2*s-1 by omega] at ha
    linarith [finer s,sq_nonneg (z s), sq_nonneg (2*z s^2)]

/-- Summing the nonnegative excesses picks a point in every nested block interval. -/
def chain (s : ℕ) (k : ℕ) := excess (2^k*s)
def forced (s : ℕ) := 2 * z s + ∑' k, chain s k

theorem chain_step (s k : ℕ) : chain s (k+1) = chain (2*s) k := by
  unfold chain
  rw [pow_succ,mul_assoc]

theorem chain_sum {s : ℕ} (hs : 5 ≤ s) :
    Summable (chain s) ∧ 2 * z s ≤ forced s ∧ forced s ≤ ordinary (s-1) := by
  have hub (k : ℕ) : ∑ i ∈ Finset.range k, chain s i ≤ width s := by
    induction k generalizing s with
    | zero => simpa using width_pos hs
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [chain_step, show chain s 0 = excess s by simp [chain]]
      have h' := ih (s := 2*s) (by omega)
      linarith [(excess_bounds hs).2]
  have h0 (i : ℕ) : 0 ≤ chain s i :=
    (excess_bounds (s := 2^i*s) (by
      have := Nat.le_mul_of_pos_left s (show 0 < (2:ℕ)^i by positivity)
      omega)).1
  have h := summable_of_sum_range_le h0 hub
  have ht := le_of_tendsto h.hasSum.tendsto_sum_nat (Eventually.of_forall hub)
  unfold forced
  unfold width at ht
  exact ⟨h,le_add_of_nonneg_right (tsum_nonneg h0), by linarith⟩

theorem forced_step {s : ℕ} (hs : 5 ≤ s) : forced s = piece s + forced (2*s) := by
  have he := ((chain_sum hs).1).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, chain_step, show chain s 0 = excess s by simp [chain]] at he
  unfold forced
  unfold excess at he
  linarith

end MersenneShifts
