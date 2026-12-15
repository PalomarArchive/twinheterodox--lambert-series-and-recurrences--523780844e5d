module
public import MersenneShifts.Construction

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

theorem tail_le {n : ℕ} (hn : 1 ≤ n) : tail n ≤ ordinary n := by
  rw [ord_eq hn, div_eq_mul_inv]
  apply hasSum_le _ (tailSum n) ((geo n).mul_right _)
  intro i
  rw [ord_eq (by omega), ← div_eq_mul_inv]
  have hp := zp (i+(n+1))
  exact div_le_div_of_nonneg_left hp.le (by linarith [zhalf hn])
    (sub_le_sub_left (za (by omega : n ≤ i+(n+1))) _)

theorem slack_gain {n : ℕ} {b : ℝ} (hn : 4 ≤ n) (lo : 3 ≤ b) (hi : b ≤ 4) :
    ordinary n + (b - 3) * z (n+1)^2 ≤ ordinary (n+1) + value (n+1) b := by
  have hp := zp n
  have he := small hn
  have h0 : 0 < 1 - z n := by linarith
  have h1 : 0 < 2 - z n := by linarith
  have h3 : 0 < 2 - z n * 3 := by linarith
  have hb : 0 < 2 - b*z n := by nlinarith
  have hw : ordinary (n+1) = z n / (2 - z n) := by
    simpa [value, ordinary] using (pay hn (b := 1) le_rfl (by norm_num))
  have key : ordinary n ≤ ordinary (n+1) + value (n+1) 3 := by
    rw [hw,ord_eq (by omega),pay hn (by norm_num) (by norm_num)]
    field_simp
    nlinarith
  have gain : value (n+1) 3 + (b-3) * z (n+1)^2 ≤ value (n+1) b := by
    rw [pay hn (by norm_num) (by norm_num),pay hn (by linarith) hi, zs]
    have hp3 : 0 < 2 - 3*z n := by linarith
    have hmul : (2-3*z n)*(2-b*z n) ≤ 4 := by
      have hc : 2-b*z n ≤ 2 := by nlinarith
      nlinarith
    have step : (b-3)*z n^2/4 ≤ (b-3)*z n^2/((2-3*z n)*(2-b*z n)) :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity) hmul
    have hb2 : 0 < 2 - z n*b := by nlinarith
    have eq : z n / (2-b*z n) - z n / (2-3*z n) =
        (b-3)*z n^2/((2-3*z n)*(2-b*z n)) := by field_simp; ring
    linarith
  linarith

theorem tiny {x : ℝ} (hx : 0 < x) (hs : x ≤ 1/8) : Target x := by
  have h := (tail_bounds 3).1
  norm_num [z] at h
  exact Or.inl ⟨hx,by linarith⟩

theorem invariant {b x : ℝ} (lo : 3 ≤ b) (hi : b ≤ 4) (hx : 0 < x) (hs : x ≤ 1/8) :
    ∀ n ≥ 3, 0 < rest b x n ∧ rest b x n ≤ ordinary n := by
  have ht := tiny hx hs
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨(start b ht).1,(start b ht).2.trans (tail_le (by decide))⟩
  | succ n hn ih =>
    rw [step hn]
    unfold digit
    split
    · rename_i hg
      have h4 : 4 ≤ n := by
        by_contra! he
        exact (not_lt_of_ge (show rest b x n ≤ tail n by
          rw [show n = 3 by omega]; exact (start b ht).2)) hg
      have hp : value (n+1) b < z n := by
        rw [pay h4 (by linarith) hi]
        have hz := zp n
        have hb : b*z n < 1 := by nlinarith [small h4]
        rw [div_lt_iff₀ (by linarith : 0 < 2 - b*z n)]
        nlinarith [mul_lt_mul_of_pos_right hb hz]
      exact ⟨by nlinarith [(tail_bounds n).1],
        by linarith [slack_gain h4 lo hi, mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg (z (n+1))),ih.2]⟩
    · rename_i hg
      split
      · rename_i ha
        rw [show value (n+1) 1 = ordinary (n+1) by simp [value,ordinary]]
        rw [tailStep] at hg
        exact ⟨by linarith,by linarith [tail_le (n := n+1) (by omega)]⟩
      · rename_i ha
        simpa [value] using And.intro ih.1 (le_of_not_gt ha)

theorem wide_construction {b x : ℝ} (lo : 3 ≤ b) (hi : b ≤ 4) (hx : 0 < x) (hs : x ≤ 1/8) :
    Expansion x (sequence x (policy b x)) := by
  apply realizes
  · exact legal lo hi x
  · filter_upwards [eventually_ge_atTop 4] with n hn
    obtain _|n := n
    · omega
    obtain ⟨hp,hr⟩ := invariant lo hi hx hs n (by omega)
    change 0 < rest b x n ∧ rest b x n ≤ 4 * z (n+1)
    rw [zs]
    exact ⟨hp,by linarith [(ord_bounds (n := n) (by omega)).2]⟩

/-- Two changes within one dyadic interval belong to a single bounded run.
Each changed term adds at least b−3 to the slack in units of the new z². -/
theorem run_bound {b x : ℝ} (lo : 3 ≤ b) (hi : b ≤ 4) (hx : 0 < x) (hs : x ≤ 1/8)
    {i j : ℕ} (hij : i ≤ j) (hd : j < 2*i)
    (hci : 1 < sequence x (policy b x) i) (hcj : 1 < sequence x (policy b x) j) :
    ((j-i : ℕ) : ℝ) * (b-3) < 2 := by
  have hi' : 4 ≤ i := by
    rcases options b x i with he|⟨he,_⟩|⟨_,he⟩
    · linarith
    · linarith
    · exact he
  obtain _|n := i
  · omega
  obtain _|m := j
  · omega
  rw [change_iff (by linarith : 1 < b) (by omega)] at hci hcj
  have h4 : 4 ≤ n := by
    by_contra! he
    exact (not_lt_of_ge (show rest b x n ≤ tail n by
      rw [show n = 3 by omega]; exact (start b (tiny hx hs)).2)) hci
  have H : ∀ k ≥ n, k ≤ m → tail k < rest b x k ∧
      ((k-n : ℕ) : ℝ) * (b-3) * z k ^ 2 ≤ ordinary k - rest b x k := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨hci, ?_⟩
      simpa using (invariant lo hi hx hs n (by omega)).2
    | succ k hk ih =>
      intro hkm
      obtain ⟨hg,hg'⟩ := ih (by omega)
      constructor
      · by_contra! hm
        exact hcj.not_ge (locked lo hi (tiny hx hs) (by omega) hg hm m hkm (by omega)).1
      · have hgain := slack_gain (n := k) (by omega) lo hi
        rw [step (by omega)]
        simp only [digit, ite_eq_left hg]
        rw [show k+1-n = k-n+1 by omega, Nat.cast_add, Nat.cast_one]
        have hm : ((k-n : ℕ) : ℝ) * (b-3) * z (k+1)^2 ≤
            ((k-n : ℕ) : ℝ) * (b-3) * z k ^ 2 := by
          have := zp (k+1)
          have := sub_nonneg.mpr lo
          gcongr
          exact za (by omega)
        linarith
  have ha := (H m (by omega) le_rfl).2
  have hw : ordinary m ≤ z m + 2 * z m ^ 2 := by
    have hm := zhalf (n := m) (by omega)
    rw [ord_eq (by omega), div_le_iff₀ (by linarith : 0 < 1-z m)]
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (z m))]
  rw [Nat.succ_sub_succ_eq_sub]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (z m))
  linarith [(tail_bounds m).1,sq_nonneg (z m)]

end MersenneShifts
