module

public import PrimeClasses.Grouping

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset Filter
open scoped Classical
variable {ι : Type} [Fintype ι] {C : ι → Set ℕ}

def harmonic (P : Set ℕ) (x : ℕ) : ℝ :=
  ∑ p ∈ (Iic x).filter (fun p => p ∈ P), (p:ℝ)⁻¹

theorem growing (sep : separated C) (hp : primesOnly C)
    (hg : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop,
      ∀ i, δ * Real.log (Real.log (Real.log x)) ≤ harmonic (C i) x)
    (b : ℕ) (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) (r : ℚ)
    (hb : 2 ≤ b) (hj : ∀ j ∈ I, j ≠ 0)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products C b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by
  apply independent sep hp _ b I q r hb hj h
  intro i hf
  let B := ∑ p ∈ hf.toFinset, (p:ℝ)⁻¹
  obtain ⟨δ,hδ,hg'⟩ := hg
  have ht : Tendsto (fun x : ℕ => δ * Real.log (Real.log (Real.log x))) atTop atTop :=
    Tendsto.const_mul_atTop hδ (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  obtain ⟨x,hx,hy⟩ := (hg'.and (ht.eventually (eventually_gt_atTop B))).exists
  have hh : harmonic (C i) x ≤ B := sum_le_sum_of_subset_of_nonneg
    (fun _ hm => hf.mem_toFinset.mpr (mem_filter.mp hm).2) (fun _ _ _ => by positivity)
  exact hy.not_ge ((hx i).trans hh)

theorem difference (sep : separated C) (hp : primesOnly C) (hi : ∀ i, (C i).Infinite)
    (b : ℕ) (hb : 2 ≤ b) (j k : ι → ℕ) (hj : j ≠ 0) (hk : k ≠ 0) (hne : j ≠ k) (q : ℚ) :
    Irrational (products C b j - (q:ℝ)*products C b k) := by
  rintro ⟨r,hr⟩
  let f := fun l => if l=j then (1:ℚ) else -q
  have h : ((-r:ℚ):ℝ) + ∑ l ∈ ({j,k} : Finset _), (f l:ℝ)*products C b l = 0 := by
    simp [f,hne,hne.symm,hr]
    ring
  have hv := (independent sep hp hi b {j,k} f (-r) hb (by simp [hj,hk]) h).2 j (by simp)
  simp [f] at hv

end PrimeClasses
