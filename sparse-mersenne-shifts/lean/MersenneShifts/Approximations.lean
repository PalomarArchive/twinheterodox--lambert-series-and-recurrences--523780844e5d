module
public import MersenneShifts.Correction

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Restoration
variable {a : ℕ → ℕ}

theorem errors (h : ∀ i, 3 ≤ a i) (ha : StrictMono a) (k : ℕ) :
    Summable (fun i => correction (a (i+k))) ∧
    0 < ∑' i, correction (a (i+k)) ∧
    ∑' i, correction (a (i+k)) ≤ 16 / 4^(a k) := by
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/4) (by norm_num) (by norm_num)).mul_right
    (12 / 4^(a k))
  have hu : ∀ i, correction (a (i+k)) ≤ (1/4 : ℝ)^i * (12 / 4^(a k)) := by
    intro i
    have hle : i + a k ≤ a (i+k) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := ha (show i+k < i+1+k by omega)
        omega
    refine (corr_bounds (h _)).2.trans ?_
    rw [one_div, inv_pow, inv_mul_eq_div, div_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [mul_comm, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hle
  have hs := Summable.of_nonneg_of_le (fun i => (corr_bounds (h (i+k))).1.le) hu hg.summable
  refine ⟨hs, hs.tsum_pos (fun i => (corr_bounds (h _)).1.le) 0 (corr_bounds (h _)).1, ?_⟩
  apply (hasSum_le hu hs.hasSum hg).trans
  norm_num
  exact le_of_eq (by ring)

theorem summable_corr (h : ∀ i, 3 ≤ a i) (ha : StrictMono a) :
    Summable (fun i => correction (a i)) := (errors h ha 0).1

theorem clear (h : ∀ i, 3 ≤ a i) (k : ℕ) :
    ∃ p : ℤ, 4 * (common a k : ℝ) * (∑ i ∈ Finset.range k, correction (a i)) = p := by
  have hterm : ∀ i, i < k → ∃ p : ℤ, 4 * (common a k : ℝ) * correction (a i) = p := by
    intro i hi
    obtain ⟨m,hm⟩ := cdvd (a:=a) hi
    refine ⟨3 * (m:ℤ), ?_⟩
    rw [corr_eq (h i),hm]
    push_cast
    have hA : (A (a i) : ℝ) ≠ 0 := by exact_mod_cast (apos (h i)).ne'
    field_simp
  choose! p hp using hterm
  refine ⟨∑ i ∈ Finset.range k, p i, ?_⟩
  rw [Finset.mul_sum,Int.cast_sum]
  exact Finset.sum_congr rfl (fun i hi => hp i (Finset.mem_range.mp hi))

/-- Clear a rational target and the first k corrections using a common denominator.
The approximation to the restored sum is always from above. -/
theorem approximate (h : ∀ i, 3 ≤ a i) (ha : StrictMono a) (x : ℚ) (k : ℕ) :
    ∃ p : ℤ, let q : ℕ := x.den * (4 * common a k)
             let L : ℝ := (x:ℝ) - ∑' i, correction (a i)
             0 < (p:ℝ) / q - L ∧ (p:ℝ) / q - L ≤ 16 / 4^(a k) := by
  obtain ⟨b,hb⟩ := clear h k
  obtain ⟨_,ht,hu⟩ := errors h ha k
  refine ⟨x.num * (4 * (common a k : ℤ)) - (x.den:ℤ)*b, ?_⟩
  dsimp only
  have hx : (x.den:ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hd : (common a k:ℝ) ≠ 0 := by exact_mod_cast (cpos h k).ne'
  have hid := (summable_corr h ha).sum_add_tsum_nat_add k
  rw [← hid, Rat.cast_def]
  push_cast
  rw [← hb]
  convert (And.intro ht hu) using 2 <;> field_simp <;> ring

end MersenneShifts.Restoration
