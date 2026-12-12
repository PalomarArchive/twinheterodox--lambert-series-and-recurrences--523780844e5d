module

public import PrimeProducts.Tails

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

theorem clear (b : ℕ) (I : Finset ℕ) (q : ℕ → ℚ) (r : ℚ) (hb : 2 ≤ b)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products b j = 0) :
    ∃ z : ℕ → ℤ, (∀ j ∈ I, z j = 0 ↔ q j = 0) ∧
      ∀ n : ℕ, ∃ w : ℤ, series b I z n = w := by
  obtain ⟨D,hD,a,ha⟩ := SparseLambert.denominators (I.sup id+1) q
  let z := fun j => (r.den:ℤ)*a j
  have he : ∀ j ∈ I, (z j:ℚ) = r.den*(D*q j) := by
    intro j hj
    have hh := ha j (mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj)))
    unfold z
    rw [Int.cast_mul,Int.cast_natCast,hh]
  refine ⟨z,?_,integer_tails b I z hb ?_⟩
  · intro j hj
    have hv : (D:ℚ) ≠ 0 := by exact_mod_cast hD
    have hr : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    simpa [hr,hv] using (show (z j:ℚ) = 0 ↔ q j = 0 by rw [he j hj];simp [hr,hv])
  refine ⟨-(D:ℤ)*r.num,?_⟩
  rw [series_zero b I z hb]
  have h₁ : ∀ j ∈ I, (z j:ℝ)*products b j =
      (r.den:ℝ)*D*((q j:ℝ)*products b j) := by
    intro j hj
    have hh := congrArg (fun s : ℚ => (s:ℝ)) (he j hj)
    push_cast at hh
    rw [hh];ring
  rw [sum_congr rfl h₁,← mul_sum,eq_neg_of_add_eq_zero_right h,Rat.cast_def]
  have hv : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  push_cast
  field_simp

theorem reduction (b : ℕ) (hb : 2 ≤ b)
    (obstruction : ∀ (I : Finset ℕ) (z : ℕ → ℤ), (∃ j ∈ I, 2 ≤ j ∧ z j ≠ 0) →
      (∀ n : ℕ, ∃ w : ℤ, series b I z n = w) → False)
    (I : Finset ℕ) (q : ℕ → ℚ) (r : ℚ) (hi : ∀ j ∈ I, 0 < j)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by
  obtain ⟨z,hz,ht⟩ := clear _ _ _ _ hb h
  have he : ∀ j ∈ I, j ≠ 1 → q j = 0 := by
    intro j hj hn
    by_contra hq
    exact obstruction I z ⟨j,hj,by have := hi j hj;omega,mt (hz j hj).mp hq⟩ ht
  have hv : ∀ j ∈ I, q j = 0 := by
    intro j hj
    by_cases h₁ : j = 1
    · subst j
      by_contra hq
      rw [sum_eq_single_of_mem 1 hj (fun k hk hn => by simp [he k hk hn])] at h
      exact linear_case b hb _ r hq ⟨0,by rw [Rat.cast_zero,add_comm,h]⟩
    exact he j hj h₁
  rw [sum_eq_zero (fun j hj => by simp [hv j hj]),add_zero] at h
  exact ⟨by exact_mod_cast h,hv⟩

end PrimeProducts
