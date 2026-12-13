module

public import PrimeClasses.Products

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {C : ι → Set ℕ}

def coeff (C : ι → Set ℕ) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (m : ℕ) :=
  ∑ j ∈ I, if layer C j m then z j else 0

theorem coeff_mass (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ)
    (h : ∀ i, active I z i → Summable (recip (C i))) :
    Summable (SparseLambert.mass (coeff C I z)) := by
  let f := fun j (m : ℕ) => |(z j:ℝ)| * (if layer C j m then (m:ℝ)⁻¹ else 0)
  have hs (j) (hj : j ∈ I) : Summable (f j) := by
    by_cases hz : z j = 0
    · simp [f,hz]
    exact (sparse_layer j (fun i hi => h i ⟨j,hj,hz,hi⟩)).mul_left _
  refine Summable.of_nonneg_of_le (fun m => SparseLambert.mass_pos _ _) ?_ (summable_sum hs)
  intro m
  rw [SparseLambert.mass,coeff,Int.cast_sum,div_eq_mul_inv]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  unfold f
  split <;> simp

theorem coeff_value (sep : separated C) (b : ℕ) (hb : 2 ≤ b)
    (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) :
    SparseLambert.value b (coeff C I z) = series C b I z 0 := by
  let f := fun j m => (z j:ℝ) * (if layer C j m then 1/((b:ℝ)^m-1) else 0)
  have hs (j) (_ : j ∈ I) : Summable (f j) := (convergence sep b j hb).1.mul_left _
  rw [SparseLambert.at_zero,SparseLambert.series,series_zero sep _ _ _ hb]
  apply Eq.trans _ ((Summable.tsum_finsetSum hs).trans (by simp only [f,products,tsum_mul_left]))
  refine tsum_congr fun m => ?_
  rw [SparseLambert.term,coeff,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  simp [f,SparseLambert.kernel,ite_mul,mul_ite]

theorem impossible (sep : separated C) (hp : primesOnly C) (hi : ∀ i, (C i).Infinite)
    (b : ℕ) (hb : 2 ≤ b) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ)
    (hn : ∃ j ∈ I, 1 ≤ deg j ∧ z j ≠ 0) (ht : ∀ n, ∃ w : ℤ, series C b I z n = w) : False := by
  have hs := coeff_mass I z (fun i ha => thin_sum i (scarce sep hp hi b hb I z ht i ha))
  obtain ⟨w,hw⟩ := ht 0
  have hf := (SparseLambert.rational_iff b _ hb hs).mp
    ⟨w,by rw [coeff_value sep b hb,hw,Rat.cast_intCast]⟩
  obtain ⟨N,hN⟩ := hf.bddAbove
  obtain ⟨j,hj,hj',hz⟩ := hn
  obtain ⟨m,hm,hl⟩ := unbounded sep hp hi j hj' N
  apply hm.not_ge
  apply hN
  change coeff C I z m ≠ 0
  rw [coeff,sum_eq_single_of_mem j hj,ite_eq_left hl]
  · exact hz
  intro k _ hn'
  exact ite_eq_right fun hk => hn' (hk.2.2.symm.trans hl.2.2)

theorem independent (sep : separated C) (hp : primesOnly C) (hi : ∀ i, (C i).Infinite)
    (b : ℕ) (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) (r : ℚ)
    (hb : 2 ≤ b) (hj : ∀ j ∈ I, j ≠ 0)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products C b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by
  refine reduction sep b hb (impossible sep hp hi b hb) I q r ?_ h
  intro j hm
  by_contra! hn
  exact hj j hm (funext fun i => Nat.eq_zero_of_le_zero ((coord j i).trans hn))

end PrimeClasses
