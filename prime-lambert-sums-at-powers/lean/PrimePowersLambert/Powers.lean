module

public import PrimePowersLambert.Masks

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

theorem mask_component (D b j p : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (hj : 0 < j) (hd : j ∣ D) :
    component (b:ℝ)⁻¹ (mask D j a) 0 p = (primePart a p:ℝ) / ((b:ℝ)^(j*p)-1) := by
  by_cases hp : p.Prime
  · have he : ∀ i, entry (b:ℝ)⁻¹ (mask D j a) 0 i p = (a p:ℝ)*ray (b:ℝ)⁻¹ (j*p) 0 i := by
      intro i
      simp only [entry,zero_add,ray]
      by_cases h : p ∣ i+1
      · rw [ite_eq_left (Nat.mem_primeFactors.mpr ⟨hp,h,by omega⟩),mask_at _ _ _ _ _ hd hp h]
        split <;> simp
      have h' : ¬ j*p ∣ i+1 := fun he => h ((dvd_mul_left ..).trans he)
      simp [Nat.mem_primeFactors,h,h']
    rw [component,funext he,tsum_mul_left,ray_sum b _ _ hb (Nat.mul_pos hj hp.pos)]
    simp [SparseLambert.kernel,primePart,hp,div_eq_mul_inv]
  rw [absent _ _ _ _ (fun h => hp h.1)]
  simp [primePart,hp]

theorem mask_series (D b j : ℕ) (a : ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b) (hD : 0 < D)
    (hj : 0 < j) (hd : j ∣ D) (hw : ∀ p, Nat.Prime p → |(a p:ℝ)| ≤ J) :
    tail (b:ℝ)⁻¹ (mask D j a) 0 = atPower b j a := by
  obtain ⟨hr,hr',_⟩ := base b hb
  rw [expansion _ _ _ _ (mask_period D j a J hD hd hw) hr (by linarith),atPower]
  apply tsum_congr
  intro p
  exact mask_component D b j p a hb hj hd

theorem powers_expansion (b : ℕ) (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b)
    (hI : ∀ j ∈ I, 0 < j) (hw : ∀ j ∈ I, ∀ p, Nat.Prime p → |(a j p:ℝ)| ≤ J) :
    tail (b:ℝ)⁻¹ (columns I a) 0 = powers b I a := by
  obtain ⟨hr,hr',_⟩ := base b hb
  have hD : 0 < modulus I := prod_pos hI
  have hd : ∀ j ∈ I, j ∣ modulus I := fun j hj => dvd_prod_of_mem (fun i => i) hj
  unfold powers
  rw [sum_congr (s₁ := I) (s₂ := I) rfl (fun j hj =>
    (mask_series _ b _ _ _ hb hD (hI j hj) (hd j hj) (hw j hj)).symm)]
  unfold tail
  rw [← Summable.tsum_finsetSum (f := fun j i =>
    (digit (mask (modulus I) j (a j)) (0+(i+1)):ℝ)*((b:ℝ)⁻¹)^(i+1))
    (fun j hj => tail_converges _ _ _ _
      (mask_period _ _ _ _ hD (hd j hj) (hw j hj)) hr (by linarith) 0)]
  apply tsum_congr
  intro i
  simp only [digit,columns,Int.cast_sum,← sum_mul]
  rw [sum_comm]

theorem rational_powers (b : ℕ) (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b)
    (hI : ∀ j ∈ I, 0 < j) (hw : ∀ j ∈ I, ∀ p, Nat.Prime p → |(a j p:ℝ)| ≤ J) :
    (∃ q : ℚ, powers b I a = q) ↔ stops I a := by
  refine ⟨fun h => ?_,finite_case I b a hb hI⟩
  obtain ⟨hr,hr',hbr⟩ := base b hb
  have hs := rational_cost _ b _ _ _ (regular_columns I a J hI hw) hr hr' hbr
    (by rw [powers_expansion b I a J hb hI hw];exact h)
  refine (summable_case I b a J hb hI hw ?_).mp h
  intro j hj
  refine Summable.of_nonneg_of_le (fun p => by unfold reciprocal; split <;> positivity) ?_ hs
  intro p
  unfold reciprocal cost
  split
  next hx => rw [ite_eq_left (detected I a p hI hx.1 ⟨j,hj,hx.2⟩)]
  split <;> positivity

end PrimePowersLambert
