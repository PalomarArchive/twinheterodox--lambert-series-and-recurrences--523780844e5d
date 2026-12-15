module
public import MersenneShifts.Rule

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

/-- Residual before the decision at n. -/
def residual (x : ℝ) (d : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => residual x d n - value n (d n (residual x d n))

def sequence (x : ℝ) (d : ℕ → ℝ → ℝ) (n : ℕ) := d n (residual x d n)

theorem realizes {x : ℝ} {d : ℕ → ℝ → ℝ}
    (valid : ∀ n, sequence x d n = 0 ∨ (1 ≤ sequence x d n ∧ sequence x d n < 2 ^ n))
    (bounds : ∀ᶠ n in atTop, 0 < residual x d n ∧ residual x d n ≤ 4 * z n) :
    Expansion x (sequence x d) := by
  have hz : Tendsto (residual x d) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => 4 * z n) atTop (𝓝 0) by simpa using zlim.const_mul 4)
    · exact bounds.mono fun _ h => h.1.le
    · exact bounds.mono fun _ h => h.2
  refine ⟨valid, ?_, ?_⟩
  · intro N
    by_contra! h
    obtain ⟨m, hm, hmn⟩ := (bounds.and (eventually_ge_atTop N)).exists
    have he : ∀ i ≥ m, residual x d i = residual x d m := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih =>
        rw [residual, show d i (residual x d i) = 0 from h i (hmn.trans hi)]
        simp [value, ih]
    have := hz.eventually (gt_mem_nhds hm.1)
    obtain ⟨i,hi,hmi⟩ := (this.and (eventually_ge_atTop m)).exists
    exact (ne_of_lt hi) (he i hmi)
  · have nonnegative (n : ℕ) : 0 ≤ value n (sequence x d n) := by
      rcases valid n with h|⟨_,h⟩
      · simp [value,h]
      · unfold value
        split
        · exact le_rfl
        · exact (one_div_pos.mpr (sub_pos.mpr h)).le
    rw [hasSum_iff_tendsto_nat_of_nonneg nonnegative]
    have hs (n : ℕ) : ∑ i ∈ Finset.range n, value i (sequence x d i) = x - residual x d n := by
      induction n with
      | zero => simp [residual]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, residual]
        unfold sequence
        ring
    simp only [hs]
    simpa using hz.const_sub x

def policy (b x : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun r => if n < 3 then (if x = 1/2 ∧ 1 ≤ n then 1 else 0) else digit b n r

def Target (x : ℝ) := (0 < x ∧ x ≤ tail 3) ∨ x = 1/2

def rest (b x : ℝ) (n : ℕ) := residual x (policy b x) (n+1)

theorem start {x : ℝ} (b : ℝ) (h : Target x) :
    0 < rest b x 3 ∧ rest b x 3 ≤ tail 3 := by
  by_cases hx : x = 1/2
  · have ht := (tail_bounds 3).1
    norm_num [rest,residual,policy,hx,value,z] at ht ⊢
    linarith
  · have ho := Or.resolve_right h hx
    simp only [one_div] at hx
    simpa [rest,residual,policy,hx,value] using ho

theorem step {n : ℕ} (hn : 3 ≤ n) (b x : ℝ) :
    rest b x (n+1) = rest b x n - value (n+1) (digit b n (rest b x n)) := by
  unfold rest
  rw [residual]
  simp only [policy, ite_eq_right (by omega : ¬ n < 3)]

theorem fits {b x : ℝ} (lo : 11/3 ≤ b) (hi : b ≤ 4) (h : Target x) :
    ∀ n ≥ 3, Fits n (rest b x n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨(start b h).1, Or.inl (start b h).2⟩
  | succ n hn ih =>
    rw [step hn]
    apply fits_step hn lo hi ih
    rintro rfl
    exact (start b h).2

theorem options (b x : ℝ) (n : ℕ) :
    sequence x (policy b x) n = 0 ∨ sequence x (policy b x) n = 1 ∧ 1 ≤ n ∨
    sequence x (policy b x) n = b ∧ 4 ≤ n := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    simp only [sequence,policy,digit]
    split_ifs <;> simp_all

theorem legal {b : ℝ} (lo : 3 ≤ b) (hi : b ≤ 4) (x : ℝ) (n : ℕ) :
    sequence x (policy b x) n = 0 ∨
      (1 ≤ sequence x (policy b x) n ∧ sequence x (policy b x) n < 2 ^ n) := by
  rcases options b x n with ho|⟨ho,hn⟩|⟨ho,hn⟩
  · exact Or.inl ho
  · rw [ho]
    have hm := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
    exact Or.inr ⟨le_rfl,by norm_num at hm; linarith⟩
  · rw [ho]
    have hm := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
    exact Or.inr ⟨by linarith, by norm_num at hm; linarith⟩

theorem construction {b x : ℝ} (lo : 11/3 ≤ b) (hi : b ≤ 4) (h : Target x) :
    Expansion x (sequence x (policy b x)) := by
  apply realizes
  · exact legal (by linarith) hi x
  · filter_upwards [eventually_ge_atTop 4] with n hn
    obtain _|n := n
    · omega
    obtain ⟨hp,hr⟩ := fits lo hi h n (by omega)
    change 0 < rest b x n ∧ rest b x n ≤ 4 * z (n+1)
    rw [zs]
    refine ⟨hp, ?_⟩
    rcases hr with ht|hw
    · linarith [(tail_bounds n).2]
    · linarith [(ord_bounds (n := n) (by omega)).2]

theorem change_iff {b x : ℝ} {n : ℕ} (lo : 1 < b) (hn : 3 ≤ n) :
    1 < sequence x (policy b x) (n+1) ↔ tail n < rest b x n := by
  simp only [sequence, policy, ite_eq_right (by omega : ¬ n < 3), changed lo, rest]

/-- Through position 2n the shortfall from the full tail is fixed. -/
theorem locked {b x : ℝ} (lo : 3 ≤ b) (hi : b ≤ 4) (h : Target x)
    {n : ℕ} (hn : 3 ≤ n) (hg : tail n < rest b x n)
    (hu : rest b x (n+1) ≤ tail (n+1)) :
    ∀ j ≥ n+1, j ≤ 2*n →
      rest b x j ≤ tail j ∧ tail j - rest b x j < z n ^ 2 := by
  have h4 : 4 ≤ n := by
    by_contra! he
    exact (not_lt_of_ge (show rest b x n ≤ tail n by
      rw [show n = 3 by omega]; exact (start b h).2)) hg
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    refine ⟨hu, ?_⟩
    have hcost : value (n+1) b < ordinary (n+1) + z n ^ 2 := by
      apply lt_of_le_of_lt _ (cost (b := 4) h4 (by norm_num) le_rfl).2
      rw [pay h4 (by linarith) hi, pay h4 (by norm_num) le_rfl]
      have hp := zp n
      have hden : 0 < 2 - 4 * z n := by linarith [small h4]
      gcongr
    rw [step hn]
    simp only [digit, ite_eq_left hg]
    rw [tailStep] at hg
    linarith
  | succ j hj ih =>
    intro hj'
    obtain ⟨hu,hd⟩ := ih (by omega)
    have hh : z n ^ 2 ≤ z (j+1) := by
      have e := za hj'
      rwa [two_mul,z,pow_add,← sq] at e
    have ht := (tail_bounds (j+1)).1
    rw [tailStep] at hd
    have ha : ordinary (j+1) < rest b x j := by nlinarith
    rw [step (by omega)]
    simp only [digit, ite_eq_right hu.not_gt, ite_eq_left ha,
      show value (j+1) 1 = ordinary (j+1) by simp [value,ordinary]]
    rw [tailStep] at hu
    constructor <;> linarith

theorem spacing {b x : ℝ} (lo : 11/3 ≤ b) (hi : b ≤ 4) (h : Target x) :
    Doubles (sequence x (policy b x)) := by
  intro i j hij hi' hj'
  have h4 : 4 ≤ i := by
    rcases options b x i with he|⟨he,_⟩|⟨_,he⟩
    · linarith
    · linarith
    · exact he
  obtain _|n := i
  · omega
  obtain _|m := j
  · omega
  rw [change_iff (by linarith : 1 < b) (by omega)] at hi' hj'
  by_contra! ht
  have hn : 3 ≤ n := by omega
  have hg : 4 ≤ n := by
    by_contra! he
    exact (not_lt_of_ge (show rest b x n ≤ tail n by
      rw [show n = 3 by omega]; exact (start b h).2)) hi'
  have hu : rest b x (n+1) ≤ tail (n+1) := by
    have hw := (fits lo hi h n hn).2.resolve_left hi'.not_ge
    rw [step hn]
    simp only [digit, ite_eq_left hi']
    linarith [(cost hg lo hi).1]
  exact hj'.not_ge (locked (by linarith) hi h hn hi' hu m (by omega) (by omega)).1

end MersenneShifts
