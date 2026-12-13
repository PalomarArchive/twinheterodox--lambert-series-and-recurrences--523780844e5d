module

public import PrimeClasses.Tails

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
variable {ι : Type} [Fintype ι]

variable {C : ι → Set ℕ}
open scoped Classical

def deg (j : ι → ℕ) := ∑ i, j i

theorem denominators (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∃ z : (ι → ℕ) → ℤ, ∀ i ∈ I, (z i:ℚ) = D*q i := by
  refine ⟨∏ i ∈ I, (q i).den, prod_ne_zero_iff.mpr (fun _ _ => Rat.den_ne_zero _),
    fun i => (∏ j ∈ (I).erase i, (q j).den : ℕ) * (q i).num, ?_⟩
  intro i hi
  rw [← prod_erase_mul (I) (fun j => (q j).den) hi, Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,mul_assoc]
  congr 1
  exact ((div_eq_iff (by exact_mod_cast (q i).den_ne_zero :
    ((q i).den : ℚ) ≠ 0)).mp (Rat.num_div_den _)).trans (mul_comm ..)

theorem clear (sep : separated C) (b : ℕ) (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) (r : ℚ) (hb : 2 ≤ b)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products C b j = 0) :
    ∃ z : (ι → ℕ) → ℤ, (∀ j ∈ I, z j = 0 ↔ q j = 0) ∧
      ∀ n : ℕ, ∃ w : ℤ, series C b I z n = w := by
  obtain ⟨D,hD,a,ha⟩ := denominators I q
  let z := fun j => (r.den:ℤ)*a j
  have he : ∀ j ∈ I, (z j:ℚ) = r.den*(D*q j) := by
    intro j hj
    have hh := ha j hj
    unfold z
    rw [Int.cast_mul,Int.cast_natCast,hh]
  refine ⟨z,?_,integer_tails sep b I z hb ?_⟩
  · intro j hj
    have hv : (D:ℚ) ≠ 0 := by exact_mod_cast hD
    have hr : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    simpa [hr,hv] using (show (z j:ℚ) = 0 ↔ q j = 0 by rw [he j hj];simp [hr,hv])
  refine ⟨-(D:ℤ)*r.num,?_⟩
  rw [series_zero sep b I z hb]
  have h₁ : ∀ j ∈ I, (z j:ℝ)*products C b j =
      (r.den:ℝ)*D*((q j:ℝ)*products C b j) := by
    intro j hj
    have hh := congrArg (fun s : ℚ => (s:ℝ)) (he j hj)
    push_cast at hh
    rw [hh];ring
  rw [sum_congr rfl h₁,← mul_sum,eq_neg_of_add_eq_zero_right h,Rat.cast_def]
  have hv : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  push_cast
  field_simp

theorem reduction (sep : separated C) (b : ℕ) (hb : 2 ≤ b)
    (obstruction : ∀ (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ), (∃ j ∈ I, 1 ≤ deg j ∧ z j ≠ 0) →
      (∀ n : ℕ, ∃ w : ℤ, series C b I z n = w) → False)
    (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) (r : ℚ) (hi : ∀ j ∈ I, 0 < deg j)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products C b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by
  obtain ⟨z,hz,ht⟩ := clear sep _ _ _ _ hb h
  have hv : ∀ j ∈ I, q j = 0 := by
    intro j hj
    by_contra hq
    exact obstruction I z ⟨j,hj,hi j hj,mt (hz j hj).mp hq⟩ ht
  rw [sum_eq_zero (fun j hj => by simp [hv j hj]),add_zero] at h
  exact ⟨by exact_mod_cast h,hv⟩

end PrimeClasses
