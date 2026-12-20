module
public import FixedShifts.Measure

@[expose] public section
noncomputable section
namespace FixedShifts
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable (E : ℕ → Bool) (k m : ℕ) (x : ℝ)

theorem good_bounds (hx : 0 < x) (hk : x ≤ 2^k) (h : x ∉ exceptional E k m) (j : ℕ) :
    0 < balance (scaled E k m) x j ∧ balance (scaled E k m) x j ≤ 2^k / 2^j := by
  induction j with
  | zero => simpa [balance] using And.intro hx hk
  | succ j ih =>
    rw [balance]
    have hp : 0 < (2:ℝ)^j := by positivity
    split
    · rename_i hl
      have hlow : (2:ℝ)^k / 2^(j+1) ≤ scaled E k m j := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (approximation E (j+m)).1
          (by positivity : (0:ℝ) ≤ 2^(m+k)))
        simp only [pow_add, pow_one]
        field_simp
        exact le_rfl
      constructor
      · exact sub_pos.mpr hl
      · rw [pow_succ] at hlow ⊢
        linarith [ih.2, show (2:ℝ)^k / (2^j * 2) * 2 = 2^k / 2^j by field_simp]
    · rename_i hl
      refine ⟨ih.1, le_of_not_gt fun hg => h (mem_iUnion.mpr ⟨j, ?_⟩)⟩
      exact ⟨hg, le_of_not_gt hl⟩

def strictDigits (i : ℕ) : Bool :=
  decide (m ≤ i ∧ 2^(m+k) * weight E i < balance (scaled E k m) x (i-m))

theorem strict_step (j : ℕ) :
    balance (scaled E k m) x (j+1) =
      balance (scaled E k m) x j - 2^(m+k) * digit E (strictDigits E k m x) (j+m) := by
  rw [balance]
  simp only [digit, strictDigits, decide_eq_true_eq, Nat.le_add_left, true_and,
    Nat.add_sub_cancel]
  unfold scaled
  split <;> simp_all

theorem good_expansion (hx : 0 < x) (hk : x ≤ 2^k) (h : x ∉ exceptional E k m) :
    ∃ D, {i | D i = true}.Infinite ∧ subsum E D = x / 2^(m+k) := by
  let D := strictDigits E k m x
  let b := balance (scaled E k m) x
  have bounds : ∀ j, 0 < b j ∧ b j ≤ 2^k / 2^j := good_bounds E k m x hx hk h
  have hz : Tendsto b atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun j => (bounds j).1.le) (fun j => (bounds j).2)
    simpa only [div_pow, one_pow, mul_zero, mul_one_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul ((2:ℝ)^k)
  have step : ∀ j, b (j+1) = b j - 2^(m+k) * digit E D (j+m) := strict_step E k m x
  refine ⟨D, infinite_of_forall_exists_gt ?_, ?_⟩
  · intro a
    by_contra! hstop
    have frozen (j : ℕ) (hj : a+1 ≤ j) : b j = b (a+1) := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        have hno : D (j+m) ≠ true := fun hi => (by have := hstop (j+m) hi; omega)
        rw [step, digit, ite_eq_right hno, mul_zero, sub_zero, ih]
    have eq := tendsto_nhds_unique hz
      (tendsto_const_nhds.congr' ((eventually_ge_atTop (a+1)).mono fun j hj => (frozen j hj).symm))
    exact (bounds _).1.ne eq
  · have bal (j : ℕ) : (∑ i ∈ Finset.range j, digit E D (i+m)) = (x - b j) / 2^(m+k) := by
      induction j with
      | zero => simp [b, balance]
      | succ j ih =>
        rw [Finset.sum_range_succ, ih, step]
        field_simp
        ring
    have before : ∑ i ∈ Finset.range m, digit E D i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [digit, D, strictDigits, not_le.mpr (Finset.mem_range.mp hi)]
    apply HasSum.tsum_eq
    rw [← hasSum_nat_add_iff' m, before, sub_zero]
    apply ((summable_nat_add_iff m).mpr (summ E D)).hasSum_iff_tendsto_nat.mpr
    simp_rw [bal]
    simpa only [sub_zero] using (tendsto_const_nhds.sub hz).div_const ((2:ℝ)^(m+k))

theorem ae_bound (k : ℕ) : ∀ᵐ x : ℝ, ∀ᶠ m in atTop, x ∉ exceptional E k m := by
  apply ae_eventually_notMem
  apply ne_of_lt
  refine lt_of_le_of_lt (tsum_le_tsum (exception_bound E k)) ?_
  have h := ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left ((2:ℝ)^k)).mul_right 2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h]
  exact ENNReal.ofReal_lt_top

/-- For any fixed list, almost every positive real works at all sufficiently late halvings. -/
theorem almost_every (E : ℕ → Bool) :
    ∀ᵐ x : ℝ, 0 < x → ∀ᶠ m : ℕ in atTop,
      ∃ D, {i | D i = true}.Infinite ∧ subsum E D = x / 2^m := by
  filter_upwards [ae_all_iff.mpr (ae_bound E)] with y hy hpos
  obtain ⟨l, hl⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop y) |>.exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hy l)
  filter_upwards [eventually_ge_atTop (N+l)] with n hn
  simpa only [show n-l+l=n by omega] using
    good_expansion E l (n-l) y hpos hl (hN _ (by omega))

end FixedShifts
