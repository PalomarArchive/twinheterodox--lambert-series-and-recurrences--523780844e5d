module
public import FixedShifts.PrimeWords.Mass
public import Mathlib.NumberTheory.Divisors

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset CoprimeSums.Sieve

/-- Weight for the loss of sifting conditions at primes in a modulus. -/
def costD (d : ℕ) : ℝ := 2^#d.primeFactors / d

theorem cost_nonneg (d : ℕ) : 0 ≤ costD d := by unfold costD; positivity

def supported (N : ℕ) (J : Finset ℕ) :=
  (Icc 1 N).filter fun d => d.primeFactors ⊆ J

variable {p N : ℕ} {J : Finset ℕ}

theorem cost_step (hp : p.Prime) (hn : p ∉ J) :
    (∑ d ∈ supported N (insert p J), costD d) ≤
      (1+4/(p:ℝ)) * ∑ d ∈ supported N J, costD d := by
  let A := supported N (insert p J)
  let D := supported N J
  have sub : D ⊆ A := by
    intro d h
    have e : d.primeFactors ⊆ J := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨(mem_filter.mp h).1, e.trans (subset_insert _ _)⟩
  have mem (d : ℕ) (hd : d ∈ A) : d ∈ D ↔ p ∉ d.primeFactors := by
    refine ⟨fun hm u => hn ((mem_filter.mp hm).2 u), fun h => ?_⟩
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨h1,fun q hq => (mem_insert.mp (h2 hq)).resolve_left
      (by rintro rfl; contradiction)⟩
  have pos (d : ℕ) (h : d ∈ A) : 0 < d := (mem_Icc.mp (mem_filter.mp h).1).1
  have cover : A \ D ⊆ A.image (p * ·) := by
    intro d hd
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hd
    have hd' := pos d ha
    have hpd := (Nat.mem_primeFactors.mp (not_not.mp (mt (mem d ha).mpr hb))).2.1
    obtain ⟨a,rfl⟩ := hpd
    have hle := Nat.le_mul_of_pos_left a hp.pos
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hd',
      hle.trans (mem_Icc.mp (mem_filter.mp ha).1).2⟩,?_⟩, rfl⟩
    exact (Nat.primeFactors_mono (dvd_mul_left _ _) hd'.ne').trans (mem_filter.mp ha).2
  have eq (d : ℕ) (hd : d ∈ A) :
      (p:ℝ) * costD (p*d) = costD d + if d ∈ D then costD d else 0 := by
    have hd' := pos d hd
    have hp' := hp.pos
    unfold costD
    rw [Nat.primeFactors_mul hp'.ne' hd'.ne', hp.primeFactors, singleton_union,
      Nat.cast_mul]
    simp only [mem d hd]
    by_cases h : p ∈ d.primeFactors
    · rw [insert_eq_of_mem h, ite_eq_right (not_not.mpr h),add_zero]
      field_simp
    · rw [card_insert_of_notMem h, ite_eq_left h,pow_succ]
      field_simp
      ring
  have bound : (p:ℝ) * (∑ d ∈ A \ D, costD d) ≤
      (∑ d ∈ A, costD d) + ∑ d ∈ D, costD d := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg cover (fun d _ _ => cost_nonneg d)) (by positivity)) ?_
    rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he), mul_sum,
      sum_congr rfl eq, sum_add_distrib, ← sum_filter,
      show A.filter (· ∈ D) = D by ext d; simp only [mem_filter, and_iff_right_of_imp (fun h => sub h)]]
  rw [sum_sdiff_eq_sub sub] at bound
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hd0 : 0 ≤ ∑ d ∈ D, costD d := sum_nonneg fun d _ => cost_nonneg d
  change (∑ d ∈ A, costD d) ≤ (1+4/(p:ℝ)) * ∑ d ∈ D, costD d
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < p-1 by linarith)
  have h : (2:ℝ) ≤ ((p:ℝ)-1)*(4/p) := by field_simp; linarith
  linarith only [bound,mul_le_mul_of_nonneg_right h hd0]

theorem cost_product (N : ℕ) (hj : ∀ p ∈ J, Nat.Prime p) :
    (∑ d ∈ supported N J, costD d) ≤ ∏ p ∈ J, (1+4/(p:ℝ)) := by
  induction J using Finset.induction_on with
  | empty =>
    have h : supported N ∅ ⊆ {1} := by
      intro d hd
      obtain ⟨h1,h2⟩ := mem_filter.mp hd
      exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp
        (subset_empty.mp h2)).resolve_left (show 0 < d from (mem_Icc.mp h1).1).ne')
    refine (sum_le_sum_of_subset_of_nonneg h (fun d _ _ => cost_nonneg d)).trans ?_
    simp [costD]
  | @insert p J hp ih =>
    rw [prod_insert hp]
    exact (cost_step (hj p (mem_insert_self ..)) hp).trans (mul_le_mul_of_nonneg_left
      (ih fun q hq => hj q (mem_insert_of_mem hq)) (by positivity))

theorem cost_sum (N : ℕ) (hj : ∀ p ∈ J, Nat.Prime p) {L : ℕ}
    (mass : ∑ p ∈ J, (1:ℝ)/p ≤ L) :
    (∑ d ∈ supported N J, costD d) ≤ (2:ℝ)^(8*L) := by
  have h₁ : ∑ i ∈ J, CoprimeSums.Sieve.p id (fun _ => {0}) i ≤ L := by
    simpa [CoprimeSums.Sieve.p] using mass
  have h₂ : ∏ p ∈ J, (1 + (2:ℝ)/p) ≤ (2:ℝ)^(4*L) := by
    simpa [U, CoprimeSums.Sieve.p, div_eq_mul_inv] using upper_product h₁
  refine (cost_product N hj).trans ?_
  rw [show 8*L=4*L*2 by omega,pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) h₂ 2)
  rw [← prod_pow]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
  rw [show (4:ℝ)/p = 2*(2/p) by ring]
  nlinarith [sq_nonneg ((2:ℝ)/p)]

end FixedShifts.Screen
