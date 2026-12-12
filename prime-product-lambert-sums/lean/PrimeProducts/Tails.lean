module

public import PrimeProducts.Linear

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

def form (I : Finset ℕ) (z : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ j ∈ I, z j * x.choose j

def term (b : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (n i : ℕ) : ℝ :=
  (form I z (n+(i+1)).primeFactors.card:ℝ) * ((b:ℝ)⁻¹)^(i+1)

def series (b : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑' i, term b I z n i

theorem term_zero (b : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (i : ℕ) :
    term b I z 0 i = ∑ j ∈ I, (z j:ℝ) * binomTerm (b:ℝ)⁻¹ j i := by
  simp only [term,zero_add,form,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_mul,mul_assoc,binomTerm]

theorem series_zero (b : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (hb : 2 ≤ b) :
    series b I z 0 = ∑ j ∈ I, (z j:ℝ) * products b j := by
  have hs := fun j (_ : j ∈ I) => (convergence b j hb).2.mul_left (z j:ℝ)
  unfold series
  simp_rw [term_zero]
  rw [Summable.tsum_finsetSum hs]
  simp_rw [tsum_mul_left,← expansion _ _ hb]

theorem summable_tail (b : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (hb : 2 ≤ b) (n : ℕ) :
    Summable (term b I z n) := by
  have hs : Summable (term b I z 0) := by
    rw [funext (term_zero b I z)]
    exact summable_sum (fun j _ => (convergence b j hb).2.mul_left _)
  apply (((summable_nat_add_iff n).mpr hs).mul_right ((b:ℝ)^n)).congr
  intro i
  rw [term,term,zero_add,show i+n+1 = n+(i+1) by omega,pow_add,inv_pow]
  field_simp

theorem integer_tails (b : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (hb : 2 ≤ b)
    (h : ∃ w : ℤ, series b I z 0 = w) (n : ℕ) : ∃ w : ℤ, series b I z n = w := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    let c := form I z (n+1).primeFactors.card
    have he : (b:ℝ) * series b I z n = c + series b I z (n+1) := by
      rw [series,(summable_tail b I z hb n).tsum_eq_zero_add,mul_add,← tsum_mul_left,series]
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

end PrimeProducts
