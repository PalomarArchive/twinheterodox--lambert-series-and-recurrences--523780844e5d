module

public import HigherLucas.Principal

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial

variable {c d : ℝ} {s : Finset ℕ} {v : ℕ → ℝ} {A : ℕ}

def poles (s : Finset ℕ) (v : ℕ → ℝ) (A : ℕ) :=
  ∏ i ∈ s, linear (v i)^A

def expansion (s : Finset ℕ) (v : ℕ → ℝ) (A : ℕ) (c : ℝ) (P : ℝ[X]) :=
  P.comp (changeAt c) * ∏ i ∈ s, (seriesAt A c (v i))^A

def crop (P : ℝ[X]) (A : ℕ) := ∑ i ∈ range A, C (P.coeff i) * X^i

lemma crop_dvd (P : ℝ[X]) (A : ℕ) : X^A ∣ P-crop P A := by
  refine X_pow_dvd_iff.mpr ?_
  intro i hi
  rw [coeff_sub,crop,finsetSum_coeff]
  simp [hi]

lemma crop_degree (P : ℝ[X]) (h : 0 < A) : (crop P A).natDegree < A := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt h (by decide : 0 < 1))
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := mem_range.mp hi
  omega

lemma prod_inverse (A : ℕ) (hc : c ≠ 0) (h : ∀ j ∈ s, c ≠ v j) :
    X^A ∣ 1 - (∏ j ∈ s, (seriesAt A c (v j))^A) * (poles s v A).comp (changeAt c) := by
  rw [poles,Polynomial.prod_comp, ← prod_mul_distrib]
  simp only [pow_comp, ← mul_pow]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj]
    have h₁ := (principal_inverse A hc (h j (by simp))).trans (one_sub_dvd_one_sub_pow _ A)
    have h₂ := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    rw [show ∀ x y : ℝ[X], 1-x*y=(1-x)+x*(1-y) from fun x y ↦ by ring]
    exact dvd_add h₁ (dvd_mul_of_dvd_right h₂ _)

lemma local_expansion (A : ℕ) (hc : c ≠ 0) (h : ∀ j ∈ s, c ≠ v j) (P : ℝ[X]) :
    X^A ∣ P.comp (changeAt c) - crop (expansion s v A c P) A * (poles s v A).comp (changeAt c) := by
  have hh := dvd_mul_of_dvd_left (crop_dvd (expansion s v A c P) A) ((poles s v A).comp (changeAt c))
  have hk := dvd_mul_of_dvd_right (prod_inverse A hc h) (P.comp (changeAt c))
  apply (dvd_add hk hh).trans
  unfold expansion
  convert (dvd_refl _) using 1
  ring

def fragment (s : Finset ℕ) (v : ℕ → ℝ) (A : ℕ) (P : ℝ[X]) (i : ℕ) :=
  (crop (expansion (s.erase i) v A (v i) P) A).comp (linear (v i)) * poles (s.erase i) v A

lemma fragment_clear (A : ℕ) {i : ℕ} (hi : i ∈ s) (hc : v i ≠ 0) (h : Set.InjOn v s)
    (P : ℝ[X]) : linear (v i)^A ∣ P-fragment s v A P i := by
  have hd : ∀ j ∈ s.erase i, v i ≠ v j :=
    fun j hj he ↦ (mem_erase.mp hj).1 (h (mem_erase.mp hj).2 hi he.symm)
  obtain ⟨Q,hQ⟩ := local_expansion A hc hd P
  have H := congrArg (fun f : ℝ[X] ↦ f.comp (linear (v i))) hQ
  simp only [sub_comp, mul_comp, comp_assoc, change_linear hc, comp_X, pow_comp,X_comp] at H
  exact ⟨Q.comp (linear (v i)),H⟩

end HigherLucas
