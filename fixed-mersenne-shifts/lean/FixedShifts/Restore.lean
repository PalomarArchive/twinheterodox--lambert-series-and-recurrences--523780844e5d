module
public import FixedShifts.Basic
public import FixedShifts.SparseLambert.Rational

@[expose] public section
noncomputable section
namespace FixedShifts
open Set

def ordinary : ℕ → Bool := fun _ => false

/-- The exponent corresponding to i is i+1. -/
def used (E D : ℕ → Bool) := {i : ℕ | 2 ≤ i ∧ E i ∧ D i}

def light (E : ℕ → Bool) := Summable (fun i : ℕ => if E i then (1:ℝ)/i else 0)

namespace Repair
variable (E D : ℕ → Bool)

def hit (i : ℕ) : ℤ := if 2 ≤ i ∧ E i ∧ D i then 1 else 0

def shifted : ℕ → ℤ
  | 0 => 0
  | n+1 => hit E D n

def coeff (i : ℕ) : ℤ := hit E D i - 2 * shifted E D i

theorem thin (h : light E) :
    Summable (SparseLambert.mass (hit E D)) ∧ Summable (SparseLambert.mass (shifted E D)) := by
  have ha : Summable (SparseLambert.mass (hit E D)) := by
    apply Summable.of_nonneg_of_le (fun i => by unfold SparseLambert.mass; positivity) _ h
    intro i
    unfold SparseLambert.mass hit
    split
    · rename_i hi
      simp [hi.2.1]
    · simp only [Int.cast_zero, abs_zero, zero_div]
      split <;> positivity
  refine ⟨ha, (summable_nat_add_iff 1).mp ?_⟩
  apply Summable.of_nonneg_of_le (fun i => by unfold SparseLambert.mass; positivity) _ ha
  intro i
  rw [SparseLambert.mass, shifted, SparseLambert.mass]
  by_cases hi : i = 0
  · simp [hi,hit]
  · exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by push_cast; linarith)

theorem thin_coeff (h : light E) : Summable (SparseLambert.mass (coeff E D)) := by
  obtain ⟨ha,hb⟩ := thin E D h
  apply Summable.of_nonneg_of_le (fun i => by unfold SparseLambert.mass; positivity) _
    (ha.add (hb.mul_left 2))
  intro i
  simp only [SparseLambert.mass, coeff, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem finite_iff : {n | coeff E D n ≠ 0}.Finite ↔ (used E D).Finite := by
  constructor
  · intro h
    apply h.subset
    intro n hn
    have ha : hit E D n = 1 := ite_eq_left hn
    change hit E D n - 2 * shifted E D n ≠ 0
    omega
  · intro h
    apply (h.union (h.image Nat.succ)).subset
    intro i hi
    by_contra hn
    have h1 : i ∉ used E D := fun hu => hn (Or.inl hu)
    have h2 : shifted E D i = 0 := by
      cases i with
      | zero => rfl
      | succ n =>
        rw [shifted, hit]
        exact ite_eq_right fun hu => hn (Or.inr ⟨n, hu, rfl⟩)
    have h0 : hit E D i = 0 := ite_eq_right h1
    exact hi (by rw [coeff, h0, h2, mul_zero, sub_zero])

def fraction (a : ℕ → ℤ) (n : ℕ) : ℝ := (a n : ℝ) / ((2:ℝ)^n-1)

theorem diff (n : ℕ) :
    2 * (digit E D n - digit ordinary D n) =
      fraction (hit E D) n - 2 * fraction (shifted E D) (n+1) := by
  unfold fraction
  rw [shifted]
  by_cases hc : 2 ≤ n ∧ E n ∧ D n
  · simp only [hit, hc, ite_true, Int.cast_one, digit, weight, ordinary,
      and_self, Bool.false_eq_true, and_false, ite_false]
    rw [pow_succ]
    have hp : (2:ℝ) ≤ 2^n := by
      simpa only [show n-1+1=n by omega] using large (n-1)
    have h1 : (2:ℝ)^n-1 ≠ 0 := by linarith
    have h2 : (2:ℝ)^n*2-1 ≠ 0 := by linarith
    have h3 : (2:ℝ)^n*2-2 ≠ 0 := by linarith
    field_simp
  · by_cases hd : D n = true
    · have h0 : ¬(2 ≤ n ∧ E n) := fun hn => hc ⟨hn.1,hn.2,hd⟩
      simp [hit, digit, ordinary, weight, h0, hd]
    · simp [digit, hd, hit]

theorem identity (h : light E) :
    SparseLambert.value 2 (coeff E D) = 2 * (subsum E D - subsum ordinary D) := by
  obtain ⟨ha,hb⟩ := thin E D h
  have aux (a : ℕ → ℤ) (hs : Summable (SparseLambert.mass a)) : Summable (fraction a) := by
    unfold fraction
    simpa only [Nat.cast_ofNat] using (SparseLambert.absolute 2 a (by decide) hs).of_abs
  have fa := aux _ ha
  have fb := aux _ hb
  have hs := ((summ E D).hasSum.sub (summ ordinary D).hasSum).mul_left 2
  have eq : (∑' n, (fraction (hit E D) n - 2 * fraction (shifted E D) (n+1))) =
      2 * (subsum E D - subsum ordinary D) := by
    apply HasSum.tsum_eq
    simp_rw [← diff]
    exact hs
  rw [← eq, fa.tsum_sub (((summable_nat_add_iff 1).mpr fb).mul_left 2), tsum_mul_left]
  have hb0 := fb.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, show fraction (shifted E D) 0 = 0 by simp [fraction],
    zero_add] at hb0
  rw [hb0, ← tsum_mul_left, ← fa.tsum_sub (fb.mul_left 2)]
  apply tsum_congr
  intro i
  simp only [coeff, Nat.cast_ofNat, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, fraction,
    sub_div, mul_div_assoc]

end Repair

/-- Restoration for every rational subsum when the changed indices have finite reciprocal mass. -/
theorem restore (E D : ℕ → Bool) (h : light E) (q : ℚ) (he : subsum E D = q) :
    (∃ y : ℚ, subsum ordinary D = y) ↔ (used E D).Finite := by
  rw [← Repair.finite_iff, ← SparseLambert.rational_iff 2 _ (by decide) (Repair.thin_coeff E D h),
    Repair.identity E D h, he]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨2*(q-y), by rw [hy]; push_cast; ring⟩
  · rintro ⟨z, hz⟩
    exact ⟨q-z/2, by push_cast; linarith⟩

end FixedShifts
