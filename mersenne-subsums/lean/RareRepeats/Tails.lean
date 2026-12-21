module

public import RareRepeats.Basic

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open Filter Topology

theorem qlt {i j : ℕ} (h : i < j) : q j < q i :=
  (qm (show i+1 ≤ j from h)).trans_lt (by rw [qs]; linarith [qp i])

theorem qzero : Tendsto q atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem wt {n : ℕ} (hn : 0 < n) : w n - q n = q n * w n := by
  have ht := two hn
  have h : (0:ℝ) < 2^n-1 := by linarith
  rw [qi]
  unfold w
  field_simp
  ring

theorem wp {n : ℕ} (hn : 0 < n) : 0 < w n := by
  exact lt_of_lt_of_le (qp n) (sub_nonneg.mp (by rw [wt hn]; exact mul_nonneg (qp n).le (wn n)))

theorem wgt {n : ℕ} (hn : 0 < n) : q n < w n := by
  exact sub_pos.mp (by rw [wt hn]; exact mul_pos (qp n) (wp hn))

theorem rgt (n : ℕ) : q n < R n := by
  have hs : (∑' i : ℕ, q (i+(n+1))) = q n := by
    unfold q
    simp_rw [pow_add]
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num),pow_succ]
    ring
  conv => lhs; rw [← hs]
  exact (((summable_nat_add_iff _).mpr (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) : Summable (fun i => q (i+(n+1))))).tsum_lt_tsum
    (fun _ => (wgt (by omega)).le) (wgt (show 0 < 0+(n+1) by omega) : q (0+(n+1)) < w (0+(n+1))) ((summable_nat_add_iff _).mpr conv)

theorem defect (n : ℕ) : R n - q n ≤ q (2*n) := by
  have t := wt (Nat.succ_pos n)
  have h := mul_le_mul_of_nonneg_left (wq (Nat.succ_pos n)) (qp (n+1)).le
  rw [qs] at t h
  rw [qd]
  linarith [half n]

def g (n : ℕ) := w n - R n

theorem gp {n : ℕ} (hn : 0 < n) : 0 < g n :=
  lt_of_lt_of_le (by have := qp n; positivity) (gap hn)

theorem gs {n : ℕ} (hn : 0 < n) : g n < 2*q (2*n) := by
  have h := mul_le_mul_of_nonneg_left (wq hn) (qp n).le
  unfold g
  rw [qd]
  linarith [rgt n, wt hn]

theorem rzero : Tendsto R atTop (𝓝 0) :=
  squeeze_zero rn rq (by simpa using qzero.const_mul 2)

theorem rmono {m n : ℕ} (h : m ≤ n) : R n ≤ R m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => linarith [splitR n, wn (n+1)]

end RareRepeats
