module

public import PrimePowersLambert.Exponents

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset SparseLambert

theorem rewrite_power (j b : ℕ) (a : ℕ → ℤ) (hj : 0 < j) :
    atPower b j a = value b (liftWeight j a) := by
  have hinj : Function.Injective (j*·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hj h
  unfold value
  rw [← hinj.tsum_eq (by
    intro e he
    by_contra hh
    apply he
    simp [missing _ _ a hh])]
  simp only [atPower,lifted j _ a hj]

theorem sum_exponents (I : Finset ℕ) (b : ℕ) (a : ℕ → ℕ → ℤ) (hI : ∀ j ∈ I, 0 < j)
    (hs : ∀ j ∈ I, Summable (fun e => (liftWeight j (a j) e:ℝ) / ((b:ℝ)^e-1))) :
    powers b I a = value b (aggregate I a) := by
  unfold powers value
  have h := Summable.tsum_finsetSum (f := fun j e => (liftWeight j (a j) e:ℝ) /
    ((b:ℝ)^e-1)) (s := I) hs
  simp only [aggregate,Int.cast_sum,div_eq_mul_inv,← sum_mul] at h ⊢
  rw [h]
  apply sum_congr rfl
  intro j hj;rw [rewrite_power j b _ (hI j hj)]
  simp [value,div_eq_mul_inv]

theorem sparse (I : Finset ℕ) (b : ℕ) (a : ℕ → ℕ → ℤ) (hb : 2 ≤ b) (hI : ∀ j ∈ I, 0 < j)
    (ha : ∀ j ∈ I, Summable (mass (primePart (a j)))) :
    (∃ r : ℚ, powers b I a = r) ↔ stops I a := by
  have hs : ∀ j ∈ I, Summable (fun e => (liftWeight j (a j) e:ℝ) / ((b:ℝ)^e-1)) := by
    intro j hj
    have h := convergence b _ hb (lift_summable j _ (hI j hj) (ha j hj)) 0
    unfold term at h
    simpa [kernel,div_eq_mul_inv] using h
  rw [sum_exponents I b a hI hs,rational_iff b _ hb (aggregate_mass I a hI ha),
    support_iff I a hI]

theorem summable_case (I : Finset ℕ) (b : ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ)
    (hb : 2 ≤ b) (hI : ∀ j ∈ I, 0 < j)
    (hw : ∀ j ∈ I, ∀ p, Nat.Prime p → |(a j p:ℝ)| ≤ J)
    (ha : ∀ j ∈ I, Summable (reciprocal (a j))) :
    (∃ r : ℚ, powers b I a = r) ↔ stops I a := by
  apply sparse I b a hb hI
  intro j hj
  refine Summable.of_nonneg_of_le (mass_pos _) (fun p => ?_) ((ha j hj).mul_left J)
  by_cases hp : p.Prime
  · by_cases h : a j p = 0
    · simp [mass,primePart,hp,h,reciprocal]
    simp only [mass,primePart,hp,ite_true,reciprocal,ne_eq,h,not_false_eq_true,
      and_self,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (hw j hj p hp) (by positivity)
  simp [mass,primePart,hp,reciprocal]

theorem finite_case (I : Finset ℕ) (b : ℕ) (a : ℕ → ℕ → ℤ)
    (hb : 2 ≤ b) (hI : ∀ j ∈ I, 0 < j) (ha : stops I a) :
    ∃ r : ℚ, powers b I a = r := by
  refine (sparse I b a hb hI ?_).mpr ha
  obtain ⟨N,hN⟩ := ha
  intro j hj
  apply summable_of_ne_finset_zero (s := range (N+1))
  intro p hp
  simp only [mem_range] at hp
  by_cases h : p.Prime
  · simp [mass,primePart,h,hN p (by omega) h j hj]
  simp [mass,primePart,h]

end PrimePowersLambert
