module

public import PrimePowersLambert.Components
public import PrimePowersLambert.Sparse

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def modulus (I : Finset ℕ) : ℕ := ∏ j ∈ I, j

def mask (D j : ℕ) (a : ℕ → ℤ) (p k : ℕ) : ℤ :=
  if (if p ∣ D then j*p else j) ∣ k then primePart a p else 0

def columns (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (p k : ℕ) : ℤ :=
  ∑ j ∈ I, mask (modulus I) j (a j) p k

theorem mask_period (D j : ℕ) (a : ℕ → ℤ) (J : ℝ)
    (hD : 0 < D) (hj : j ∣ D) (hw : ∀ p, Nat.Prime p → |(a p:ℝ)| ≤ J) :
    Regular (D*D) (|J|+1) (mask D j a) := by
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro p k
    have hn : (0:ℝ) ≤ |J|+1 := by positivity
    unfold mask
    by_cases h : (if p ∣ D then j*p else j) ∣ k
    · rw [ite_eq_left h,primePart]
      split
      next hp => exact (hw p hp).trans ((le_abs_self J).trans (by linarith))
      simpa using hn
    rw [ite_eq_right h,Int.cast_zero,abs_zero];exact hn
  intro p i k h
  have hd : (if p ∣ D then j*p else j) ∣ D*D := by
    split
    next hp => exact mul_dvd_mul hj hp
    exact dvd_mul_of_dvd_left hj _
  unfold mask
  simp only [h.dvd_iff hd]

theorem regular_columns (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hI : ∀ j ∈ I, 0 < j)
    (hw : ∀ j ∈ I, ∀ p, Nat.Prime p → |(a j p:ℝ)| ≤ J) :
    Regular (modulus I * modulus I) (I.card*(|J|+1)+1) (columns I a) := by
  have hD : 0 < modulus I := prod_pos hI
  have hm : ∀ j ∈ I, Regular (modulus I * modulus I) (|J|+1) (mask (modulus I) j (a j)) :=
    fun j hj => mask_period _ _ _ _ hD (dvd_prod_of_mem (fun j => j) hj) (hw j hj)
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro p k
    rw [columns,Int.cast_sum]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (s := I) fun j hj => (hm j hj).2.2.1 p k).trans
    rw [sum_const,nsmul_eq_mul];linarith
  intro p i k h
  exact sum_congr rfl fun j hj => (hm j hj).2.2.2 p i k h

theorem mask_at (D j p k : ℕ) (a : ℕ → ℤ) (hj : j ∣ D) (hp : p.Prime) (hk : p ∣ k) :
    mask D j a p k = if j*p ∣ k then a p else 0 := by
  simp only [mask,primePart,ite_eq_left hp]
  by_cases h : p ∣ D
  · rw [ite_eq_left h]
  have hc := (hp.coprime_iff_not_dvd.mpr (fun hv => h (hv.trans hj))).symm
  have he : j ∣ k ↔ j*p ∣ k :=
    ⟨fun hv => hc.mul_dvd_of_dvd_of_dvd hv hk,fun hv => (dvd_mul_right ..).trans hv⟩
  rw [ite_eq_right h,if_congr he rfl rfl]

theorem detected (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (p : ℕ)
    (hI : ∀ j ∈ I, 0 < j) (hp : p.Prime) (ha : ∃ j ∈ I, a j p ≠ 0) :
    active (columns I a) p := by
  let S := I.filter fun j => a j p ≠ 0
  obtain ⟨i,hi,hv⟩ := ha
  have hS : S.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hv⟩⟩
  let j := S.min' hS
  obtain ⟨hj,hne⟩ := mem_filter.mp (S.min'_mem hS)
  have hd : ∀ k ∈ I, k ∣ modulus I := fun k hk => dvd_prod_of_mem (fun i => i) hk
  have h : p ∣ j*p := dvd_mul_left ..
  refine ⟨hp,j*p,?_⟩
  rw [columns,sum_eq_single_of_mem j hj,mask_at _ _ _ _ _ (hd j hj) hp h,ite_eq_left (dvd_refl _)]
  · exact hne
  intro k hk hkj
  rw [mask_at _ _ _ _ _ (hd k hk) hp h]
  split
  next he =>
    by_contra hn
    exact hkj (le_antisymm (Nat.le_of_dvd (hI j hj) (Nat.dvd_of_mul_dvd_mul_right hp.pos he))
      (S.min'_le k (mem_filter.mpr ⟨hk,hn⟩)))
  rfl

end PrimePowersLambert
