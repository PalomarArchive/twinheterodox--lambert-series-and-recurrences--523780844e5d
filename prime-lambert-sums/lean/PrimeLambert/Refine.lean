module

public import PrimeLambert.Weights

@[expose] public section
noncomputable section
namespace PrimeLambert
open Finset


theorem rational_iff {ι : Type} [Fintype ι] (d a : ι → ℕ) (c : ι → ℚ)
    (D : ℕ) (hD : 0 < D) (hd : ∀ i, d i ∣ D) (hf : Free D) (u : ℚ) :
    (∑ i, (c i : ℝ) * classSum (d i) (a i)) = (u : ℝ) ↔
      (∀ b ∈ reduced D, weight d a c b = 0) ∧ u = exceptional D (weight d a c) := by
  rw [refinement d a c D hD hd, ← eq_sub_iff_add_eq, ← Rat.cast_sub]
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := hf _ _ h
    exact ⟨h₁,sub_eq_zero.mp h₂⟩
  · rintro ⟨h,rfl⟩
    rw [sub_self, Rat.cast_zero]
    exact sum_eq_zero fun i hi => by rw [h i hi]; simp

theorem correction : classSum 3 2 - classSum 6 5 = 1/3 := by
  let w := fun p : ℕ => if p % 3 = 2 then (1:ℚ) else 0
  have h : ∀ p, w (p % 6) = w p := by
    intro p; simp only [w, Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
  have e : classSum 3 2 = series (fun p => (w p : ℝ)) := by
    unfold classSum; congr 1; ext p
    by_cases b : p % 3 = 2 <;> simp [w,b]
  rw [e, decompose 6 (by decide) w h, show reduced 6 = {1,5} by decide,
    exceptional, show Nat.primeFactors 6 = {2,3} by
      rw [show (6:ℕ) = 2*3 by rfl, Nat.primeFactors_mul (by decide) (by decide),
        (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors, singleton_union]]
  norm_num [w]

end PrimeLambert
