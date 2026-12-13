module

public import PrimeClasses.Expansion

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
variable {ι : Type} [Fintype ι]

def form (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (x : ι → ℕ) : ℤ :=
  ∑ j ∈ I, z j * ways j x

variable (C : ι → Set ℕ)

def term (b : ℕ) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (n i : ℕ) : ℝ :=
  (form I z (counts C (n+(i+1))):ℝ) * ((b:ℝ)⁻¹)^(i+1)

def series (b : ℕ) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (n : ℕ) : ℝ :=
  ∑' i, term C b I z n i

theorem term_zero (b : ℕ) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (i : ℕ) :
    term C b I z 0 i = ∑ j ∈ I, (z j:ℝ) * binomTerm C (b:ℝ)⁻¹ j i := by
  simp only [term,zero_add,form,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_mul,mul_assoc,binomTerm]

variable {C}

theorem series_zero (sep : separated C) (b : ℕ) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (hb : 2 ≤ b) :
    series C b I z 0 = ∑ j ∈ I, (z j:ℝ) * products C b j := by
  have hs := fun j (_ : j ∈ I) => (convergence sep b j hb).2.mul_left (z j:ℝ)
  unfold series
  simp_rw [term_zero]
  rw [Summable.tsum_finsetSum hs]
  simp_rw [tsum_mul_left,← expansion sep _ _ hb]

theorem summable_tail (sep : separated C) (b : ℕ) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (hb : 2 ≤ b) (n : ℕ) :
    Summable (term C b I z n) := by
  have hs : Summable (term C b I z 0) := by
    rw [funext (term_zero C b I z)]
    exact summable_sum (fun j _ => (convergence sep b j hb).2.mul_left _)
  apply (((summable_nat_add_iff n).mpr hs).mul_right ((b:ℝ)^n)).congr
  intro i
  rw [term,term,zero_add,show i+n+1 = n+(i+1) by omega,pow_add,inv_pow]
  field_simp

theorem integer_tails (sep : separated C) (b : ℕ) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (hb : 2 ≤ b)
    (h : ∃ w : ℤ, series C b I z 0 = w) (n : ℕ) : ∃ w : ℤ, series C b I z n = w := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    let c := form I z (counts C (n+1))
    have he : (b:ℝ) * series C b I z n = c + series C b I z (n+1) := by
      rw [series,(summable_tail sep b I z hb n).tsum_eq_zero_add,mul_add,← tsum_mul_left,series]
      congr 1
      · simp only [term,zero_add,pow_one,c];field_simp
      apply tsum_congr
      intro i
      rw [term,term,show n+(i+1+1)=n+1+(i+1) by omega,pow_succ' _ (i+1)]
      field_simp
    refine ⟨(b:ℤ)*w-c,?_⟩
    push_cast
    rw [hw] at he
    linarith

end PrimeClasses
