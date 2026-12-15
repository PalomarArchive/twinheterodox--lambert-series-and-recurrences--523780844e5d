module
public import MersenneShifts.Blocks

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

def Admissible (x : ℝ) (u : ℕ → ℝ) : Prop :=
  Expansion x u ∧ (∀ n, u n = 0 ∨ u n = 1 ∨ u n = 4) ∧
    ∀ i j : ℕ, i < j → u i = 4 → u j = 4 → 2*i - 1 ≤ j

def remaining (u : ℕ → ℝ) (n : ℕ) := ∑' i, value (i+n) (u (i+n))

variable {x : ℝ} {u : ℕ → ℝ} {s : ℕ}

theorem remaining_sum (h : Admissible x u) (n : ℕ) :
    HasSum (fun i => value (i+n) (u (i+n))) (remaining u n) :=
  ((summable_nat_add_iff n).mpr h.1.2.2.summable).hasSum

theorem unfold_sum (h : Admissible x u) (n : ℕ) :
    remaining u n = value n (u n) + remaining u (n+1) := by
  have e := (hasSum_nat_add_iff' 1).mpr (remaining_sum h n)
  simp only [Finset.sum_range_one, zero_add, add_assoc, Nat.add_comm 1 n] at e
  have := e.unique (remaining_sum h (n+1))
  linarith

theorem remaining_pos (h : Admissible x u) (n : ℕ) : 0 < remaining u n := by
  obtain ⟨j,hj,hne⟩ := h.1.2.1 n
  apply (remaining_sum h n).summable.tsum_pos (fun _ => nonneg h.1 _) (j-n)
  rw [Nat.sub_add_cancel hj, value, ite_eq_right hne]
  exact one_div_pos.mpr (sub_pos.mpr ((h.1.1 j).resolve_left hne).2)

theorem must_skip (h : Admissible x u) {j : ℕ} (he : remaining u j ≤ ordinary j) :
    u j = 0 ∧ remaining u (j+1) = remaining u j := by
  have eq := unfold_sum h j
  have hz : u j = 0 := by
    by_contra hne
    obtain ⟨hl,hr⟩ := (h.1.1 j).resolve_left hne
    have hw : ordinary j ≤ value j (u j) := by
      rw [value,ite_eq_right hne,ordinary]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith [remaining_pos h (j+1)]
  exact ⟨hz,by simpa [hz,value] using eq.symm⟩

theorem competitor (h : Admissible x u) (hs : 5 ≤ s) {n : ℕ} (hn : s ≤ n) :
    remaining u (n+1) ≤ tail n + 3 * gainFactor s * (z n ^ 2 / 3) := by
  apply hasSum_le _ (remaining_sum h (n+1))
    ((tailSum n).add ((squares n).mul_left (3 * gainFactor s)))
  intro i
  let j := i+(n+1)
  have hj : s ≤ j := by unfold j; omega
  have hz := za hj
  have hp := zp s
  have hq := zp j
  have ht := tiny_z hs
  have hg : gainFactor j ≤ gainFactor s := by
    unfold gainFactor
    apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  change value j (u j) ≤ ordinary j + 3 * gainFactor s * z j ^ 2
  have h0 : 0 ≤ 3 * gainFactor s * z j ^ 2 := by
    have h1 : 0 < gainFactor s := by linarith [(factor_bounds hs).1]
    positivity
  rcases h.2.1 j with hu|hu|hu
  · rw [hu,show value j 0 = 0 by simp [value]]
    nlinarith [(ord_bounds (n := j) (by omega)).1]
  · rw [hu,show value j 1 = ordinary j by simp [value,ordinary]]
    linarith
  · rw [hu,(four (s := j) (by omega)).2]
    linarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (z j))]

theorem block_first (h : Admissible x u) (hs : 5 ≤ s)
    {y : ℝ} (hy : 2*z (2*s) ≤ y) (ht : remaining u s = piece s + y) :
    u s = 4 := by
  have hp := pinned hs
  have hf := hy
  have he := unfold_sum h s
  rw [ht] at he
  have hb := competitor h hs le_rfl
  rcases h.2.1 s with hu|hu|hu
  · rw [hu,show value s 0 = 0 by simp [value]] at he
    linarith [(ord_bounds (n := s) (by omega)).1, zp s, sq_nonneg (z s)]
  · rw [hu,show value s 1 = ordinary s by simp [value,ordinary]] at he
    linarith
  · exact hu

theorem block_middle (h : Admissible x u) (hs : 5 ≤ s)
    {y : ℝ} (hy : 2*z (2*s) ≤ y) (ht : remaining u s = piece s + y) :
    ∀ j ≥ s, j ≤ 2*s-2 →
    remaining u (j+1) = tail j - tail (2*s-2) + y ∧ (s < j → u j = 1) := by
  have h4 := block_first h hs hy ht
  intro j hj
  induction j,hj using Nat.le_induction with
  | base =>
    intro _
    have he := unfold_sum h s
    rw [ht,piece,h4] at he
    exact ⟨by linarith,by simp⟩
  | succ j hj ih =>
    intro hcut
    have he := (ih (by omega)).1
    rw [tailStep j] at he
    have hu : u (j+1) = 1 := by
      rcases h.2.1 (j+1) with h0|h1|hc
      · have hm := unfold_sum h (j+1)
        rw [h0,show value (j+1) 0 = 0 by simp [value]] at hm
        have hmax := competitor h hs (by omega : s ≤ j+1)
        have htail := finer (2*s-2)
        have hz := za hcut
        rw [cutoff_z hs] at htail hz
        have hmin := hy
        rw [double_z] at hmin
        have hsmall := tiny_z hs
        have hcost := mul_le_mul_of_nonneg_right (factor_bounds hs).2 (sq_nonneg (z (j+1)))
        have hz' := tiny_z (s := j+1) (by omega)
        have hh : z s ^ 2 ≤ 1/32 := by nlinarith [zp s]
        linarith [(ord_bounds (n := j+1) (by omega)).1,
          mul_le_mul_of_nonneg_right hz' (zp (j+1)).le,
          mul_le_mul_of_nonneg_right hh (sq_nonneg (z s)),sq_pos_of_pos (zp s)]
      · exact h1
      · have := h.2.2 s (j+1) (by omega) h4 hc
        omega
    have hh := unfold_sum h (j+1)
    rw [hu,show value (j+1) 1 = ordinary (j+1) by simp [value,ordinary]] at hh
    exact ⟨by linarith,fun _ => hu⟩

theorem first_forced (h : Admissible x u) (hs : 5 ≤ s) (ht : remaining u s = forced s) :
    u s = 4 :=
  block_first h hs (chain_sum (s := 2*s) (by omega)).2.1 (ht.trans (forced_step hs))

theorem middle (h : Admissible x u) (hs : 5 ≤ s) (ht : remaining u s = forced s) :
    ∀ j ≥ s, j ≤ 2*s-2 →
    remaining u (j+1) = tail j - tail (2*s-2) + forced (2*s) ∧ (s < j → u j = 1) :=
  block_middle h hs (chain_sum (s := 2*s) (by omega)).2.1 (ht.trans (forced_step hs))

theorem next_forced (h : Admissible x u) (hs : 5 ≤ s) (ht : remaining u s = forced s) :
    u (2*s-1) = 0 ∧ remaining u (2*s) = forced (2*s) := by
  have hm := (middle h hs ht (2*s-2) (by omega) le_rfl).1
  rw [show 2*s-2+1 = 2*s-1 by omega, sub_self,zero_add] at hm
  obtain ⟨hu,he⟩ := must_skip h (hm.le.trans (chain_sum (s := 2*s) (by omega)).2.2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*s),hm] at he
  exact ⟨hu,he⟩

end MersenneShifts
