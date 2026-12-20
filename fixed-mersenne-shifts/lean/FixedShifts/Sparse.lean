module
public import FixedShifts.Factors
public import FixedShifts.Restore
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace FixedShifts
open Finset Filter

/-- Exponent n+1 is represented by index n. -/
def through (E : ℕ → Bool) (N : ℕ) := (range N).filter fun n => E n = true

namespace Screen
def bill (k : ℕ) := size k * firstBound k
def price (k : ℕ) := scale k * bill k

theorem bill_mono : Monotone bill := by
  intro k l h
  unfold bill size firstBound rate
  gcongr

namespace Schedule
open scoped Classical
variable (F : Schedule)

def pattern (n : ℕ) := decide (F.moved (n+1))

theorem pattern_iff (n : ℕ) : F.pattern n ↔ F.moved (n+1) := by simp [pattern]

theorem untouched {n : ℕ} (hn : n < F.start) : F.pattern n = false := by
  by_contra! h
  have := (F.moved_large ((F.pattern_iff n).mp (by simpa using h))).1
  omega

def shifts (i : ℕ) := (F.list i).image (·-1)

theorem shifts_bound {i : ℕ} (hi : F.start ≤ i) :
    #(F.shifts i) ≤ bill (F.K i) :=
  card_image_le.trans (changes_count (F.block hi))

theorem shifts_large {i n : ℕ} (hn : n ∈ F.shifts i) : cut (F.K i) i ≤ n := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
  have := (changed hd).1
  omega

theorem cover {N n : ℕ} (hn : n ∈ through F.pattern N) :
    ∃ i ∈ Ico F.start N, n ∈ F.shifts i := by
  obtain ⟨hn',h⟩ := mem_filter.mp hn
  obtain ⟨i,hi,hd⟩ := (F.pattern_iff n).mp h
  have h₁ := (changed hd).1
  have h₂ := (F.ok i hi).level.2.1
  have := mem_range.mp hn'
  exact ⟨i,mem_Ico.mpr ⟨hi,by omega⟩,mem_image.mpr ⟨n+1,hd,rfl⟩⟩

theorem mass_block {i : ℕ} (hi : F.start ≤ i) :
    (∑ n ∈ F.shifts i, (1:ℝ)/n) ≤ 1/(i:ℝ)^2 := by
  have h := F.ok i hi
  have hip : 0 < i := lt_of_lt_of_le (by decide) h.large
  have hc : #(F.shifts i) ≤ i^2 :=
    (F.shifts_bound hi).trans (by rw [sq]; exact Nat.mul_le_mul h.sz h.count)
  calc
    _ ≤ ∑ _ ∈ F.shifts i, (1:ℝ)/(i:ℝ)^4 := by
      refine sum_le_sum fun n hn => div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      exact_mod_cast h.cheap.trans (F.shifts_large hn)
    _ ≤ (i:ℝ)^2 * (1/(i:ℝ)^4) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by field_simp

theorem light_pattern : light F.pattern := by
  have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  refine summable_of_sum_range_le (c:=∑' i : ℕ, 1/(i:ℝ)^2)
    (fun _ => by split <;> positivity) fun N => ?_
  rw [← sum_filter]
  let A := through F.pattern N
  let I := Ico F.start N
  calc
    (∑ n ∈ A, (1:ℝ)/n) ≤ ∑ n ∈ A, ∑ i ∈ I,
        if n ∈ F.shifts i then (1:ℝ)/n else 0 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨i,hi,he⟩ := F.cover hn
      have hu := single_le_sum (f:=fun u => if n ∈ F.shifts u then (1:ℝ)/n else 0)
        (fun _ _ => by split <;> positivity) hi
      rwa [ite_eq_left he] at hu
    _ ≤ ∑ i ∈ I, 1/(i:ℝ)^2 := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter]
      exact le_trans (sum_le_sum_of_subset_of_nonneg (fun _ hn => (mem_filter.mp hn).2)
        (fun _ _ _ => by positivity)) (F.mass_block (mem_Ico.mp hi).1)
    _ ≤ _ := h.sum_le_tsum _ (fun _ _ => by positivity)

theorem count {N : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (hp : ∀ i ≥ F.start, cut (F.K i) i ≤ N → (price (F.K i):ℝ) ≤ g) :
    (#(through F.pattern N):ℝ) ≤ g * Nat.log 2 N := by
  let J := (Ico F.start N).filter fun i => cut (F.K i) i ≤ N
  by_cases he : J.Nonempty
  case neg =>
    have h : through F.pattern N = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨i,hi,hd⟩ := F.cover hn
      exact he ⟨i,mem_filter.mpr ⟨hi,(F.shifts_large hd).trans (mem_range.mp (mem_filter.mp hn).1).le⟩⟩
    rw [h,card_empty,Nat.cast_zero]
    positivity
  let i := J.max' he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (J.max'_mem he)
  have ht := (mem_Ico.mp h₁).1
  have hc : through F.pattern N ⊆ J.biUnion F.shifts := by
    intro n hn
    obtain ⟨j,hj,hd⟩ := F.cover hn
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,(F.shifts_large hd).trans
      (mem_range.mp (mem_filter.mp hn).1).le⟩,hd⟩
  have hm : #J ≤ i+1 := by
    have sub : J ⊆ range (i+1) :=
      fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ j hj))
    exact (card_le_card sub).trans_eq (card_range _)
  have hcard : #(through F.pattern N) ≤ (i+1)*bill (F.K i) :=
    (card_le_card hc).trans ((card_biUnion_le_card_mul _ _ _ (fun j hj =>
      (F.shifts_bound (mem_Ico.mp (mem_filter.mp hj).1).1).trans
        (bill_mono (F.mono (le_max' _ j hj))))).trans (Nat.mul_le_mul_right _ hm))
  have hl : 4^height (F.K i) i ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) h₂
  have hindex := (show i+1 ≤ i+F.K i+1 by omega).trans ((level_upper _ _).trans
    (Nat.mul_le_mul_right _ hl))
  have hq : #(through F.pattern N) ≤ price (F.K i) * Nat.log 2 N :=
    hcard.trans ((Nat.mul_le_mul_right _ hindex).trans_eq (by unfold price;ring))
  exact le_trans (by exact_mod_cast hq : (#(through F.pattern N):ℝ) ≤
    (price (F.K i):ℝ) * Nat.log 2 N)
    (mul_le_mul_of_nonneg_right (hp i ht h₂) (by positivity))

end Schedule
end Screen
end FixedShifts
