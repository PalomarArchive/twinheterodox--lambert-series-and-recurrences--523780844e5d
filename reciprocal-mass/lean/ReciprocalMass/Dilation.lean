module

public import ReciprocalMass.Ranges
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical

def value (b : ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑' d : ℕ, (a d : ℝ) / ((b : ℝ)^d - 1)

def lambert (b : ℕ) (A : ℕ → Prop) : ℝ :=
  ∑' d : ℕ, if A d then 1 / ((b : ℝ)^d - 1) else 0

def combination (b : ℕ) (A : ℕ → Prop) (S : Finset ℕ) (c : ℕ → ℚ) : ℝ :=
  ∑ j ∈ S, (c j : ℝ) * lambert (b^j) A

theorem lambert_sum (b : ℕ) (hb : 2 ≤ b) (A : ℕ → Prop) :
    HasSum (fun d : ℕ => if A d then 1 / ((b : ℝ)^d - 1) else 0) (lambert b A) := by
  have h : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hg := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h)).mul_left 2
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ hg
  · intro d
    have hp : 1 ≤ (b:ℝ)^d := one_le_pow₀ h.le
    split
    · exact div_nonneg zero_le_one (sub_nonneg.mpr hp)
    · exact le_rfl
  intro d
  split
  · by_cases hd : d = 0
    · simp [hd]
    have hp : (2:ℝ) ≤ (b:ℝ)^d :=
      (show (2:ℝ) ≤ b by exact_mod_cast hb).trans (le_self_pow₀ h.le hd)
    rw [inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  · positivity

variable {A : ℕ → Prop} [DecidablePred A] {b : ℕ} {S : Finset ℕ} {c : ℕ → ℚ}

theorem grouped_sum (hb : 2 ≤ b) (hp : ∀ j ∈ S, 0 < j) :
    HasSum (fun n : ℕ => (grouped A S c n : ℝ) / ((b:ℝ)^n - 1)) (combination b A S c) := by
  simp only [grouped, Rat.cast_sum, sum_div, combination]
  apply hasSum_sum
  intro j hj
  have hj0 := hp j hj
  have hi : Function.Injective (fun d : ℕ => j*d) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hj0 h
  apply (hi.hasSum_iff _).mp
  · have hl := (lambert_sum (b^j) (hb.trans (Nat.le_self_pow (by omega) b)) A).mul_left (c j:ℝ)
    convert hl using 1
    ext d
    simp only [Function.comp_apply,dvd_mul_right,true_and,Nat.mul_div_cancel_left _ hj0,
      Nat.cast_pow, pow_mul]
    by_cases h : A d <;> simp [h,div_eq_mul_inv]
  · intro n hn
    have hh : ¬ j ∣ n := fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩
    simp [hh]

def Bounded (a : ℕ → ℤ) : Prop := ∃ H : ℕ, ∀ d, |a d| ≤ H
def support (a : ℕ → ℤ) (d : ℕ) := a d ≠ 0

theorem clear (A : ℕ → Prop) [DecidablePred A] (S : Finset ℕ) (c : ℕ → ℚ) :
    ∃ (a : ℕ → ℤ) (D : ℕ), 0 < D ∧ Bounded a ∧
      ∀ n, (a n : ℚ) = D * grouped A S c n := by
  let D := ∏ j ∈ S, (c j).den
  let z (j : ℕ) : ℤ := (D / (c j).den : ℕ) * (c j).num
  have hz (j : ℕ) (hj : j ∈ S) : (z j : ℚ) = D * c j := by
    have hm : D / (c j).den * (c j).den = D :=
      Nat.div_mul_cancel (dvd_prod_of_mem (fun i => (c i).den) hj)
    have he : ((D / (c j).den : ℕ):ℚ) * (c j).den = D := by exact_mod_cast hm
    simp only [z,Int.cast_mul,Int.cast_natCast]
    rw [← he, mul_assoc, show ((c j).den:ℚ) * c j = (c j).num by
      rw [mul_comm, ← eq_div_iff (by exact_mod_cast (c j).den_ne_zero)]
      exact (Rat.num_div_den _).symm]
  refine ⟨fun n => ∑ j ∈ S, if j ∣ n ∧ A (n/j) then z j else 0, D,
    prod_pos (fun j _ => (c j).den_pos), ⟨∑ j ∈ S, (z j).natAbs,?_⟩, ?_⟩
  · intro n
    rw [Nat.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    split <;> simp
  · intro n
    rw [Int.cast_sum,grouped,mul_sum]
    exact sum_congr rfl (fun j hj => by split <;> simp [hz j hj])

theorem rational_clear (hb : 2 ≤ b) (hp : ∀ j ∈ S, 0 < j)
    (hq : ∃ q : ℚ, combination b A S c = q) :
    ∃ a : ℕ → ℤ, Bounded a ∧ (∃ q : ℚ, value b a = q) ∧
      ∀ n, support a n ↔ grouped A S c n ≠ 0 := by
  obtain ⟨a,D,hD,ha,he⟩ := clear A S c
  obtain ⟨q,hq⟩ := hq
  refine ⟨a,ha,⟨D*q,?_⟩,?_⟩
  · have h := (grouped_sum (A := A) (c := c) hb hp).mul_left (D:ℝ)
    rw [hq] at h
    rw [Rat.cast_mul,Rat.cast_natCast,← h.tsum_eq]
    apply tsum_congr
    intro n
    have h' := congrArg (fun r : ℚ => (r:ℝ)) (he n)
    simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast] at h'
    rw [h', mul_div_assoc]
  intro n
  have hd : (D:ℚ) ≠ 0 := by positivity
  unfold support
  rw [← Int.cast_ne_zero (α := ℚ), he]
  simp [hd]

theorem finite_group (hb : 2 ≤ b) (hp : ∀ j ∈ S, 0 < j)
    (hf : ∀ᶠ n : ℕ in atTop, grouped A S c n = 0) :
    ∃ q : ℚ, combination b A S c = q := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  refine ⟨∑ n ∈ range N, grouped A S c n / ((b:ℚ)^n-1), ?_⟩
  rw [← (grouped_sum (A := A) (c := c) hb hp).tsum_eq, tsum_eq_sum (s := range N)]
  · push_cast
    rfl
  · intro n hn
    rw [hN n (le_of_not_gt (mt mem_range.mpr hn))]
    simp

end ReciprocalMass
