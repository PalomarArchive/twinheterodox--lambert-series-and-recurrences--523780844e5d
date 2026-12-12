module

public import SparseLambert.Sets

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem combine (b m : ℕ) (a : ℕ → ℕ → ℤ) (z : ℕ → ℤ) (hb : 2 ≤ b)
    (ha : ∀ i ∈ range m, Summable (mass (a i))) :
    Summable (mass (fun e => ∑ i ∈ range m, z i * a i e)) ∧
    value b (fun e => ∑ i ∈ range m, z i * a i e) =
      ∑ i ∈ range m, (z i:ℝ) * value b (a i) := by
  constructor
  · refine summable_of_sum_le (fun _ => mass_pos ..)
      (c := ∑ i ∈ range m, |(z i:ℝ)| * ∑' e, mass (a i) e) ?_
    intro S
    calc
      _ ≤ ∑ e ∈ S, ∑ i ∈ range m, |(z i:ℝ)| * mass (a i) e := by
        apply sum_le_sum
        intro e _
        simp only [mass,Int.cast_sum,Int.cast_mul,div_eq_mul_inv,← mul_assoc,← sum_mul,← abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro i hi;rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((ha i hi).sum_le_tsum S (fun e _ => mass_pos _ _))
          (abs_nonneg _)
  · simp only [at_zero,series,term,Int.cast_sum,Int.cast_mul,sum_mul,← tsum_mul_left, mul_assoc]
    exact Summable.tsum_finsetSum (f := fun i e => (z i:ℝ) * ((a i e : ℝ) * kernel b e 0))
      (fun i hi => (convergence b (a i) hb (ha i hi) 0).mul_left _)

theorem denominators (m : ℕ) (q : ℕ → ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∃ z : ℕ → ℤ, ∀ i ∈ range m, (z i:ℚ) = D*q i := by
  refine ⟨∏ i ∈ range m, (q i).den, prod_ne_zero_iff.mpr (fun _ _ => Rat.den_ne_zero _),
    fun i => (∏ j ∈ (range m).erase i, (q j).den : ℕ) * (q i).num, ?_⟩
  intro i hi
  rw [← prod_erase_mul (range m) (fun j => (q j).den) hi, Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,mul_assoc]
  congr 1
  exact ((div_eq_iff (by exact_mod_cast (q i).den_ne_zero :
    ((q i).den : ℚ) ≠ 0)).mp (Rat.num_div_den _)).trans (mul_comm ..)

theorem relations (b m : ℕ) (a : ℕ → ℕ → ℤ) (q : ℕ → ℚ) (hb : 2 ≤ b)
    (ha : ∀ i ∈ range m, Summable (mass (a i))) :
    (∃ r : ℚ, ∑ i ∈ range m, (q i:ℝ) * value b (a i) = r) ↔
      ∃ N : ℕ, ∀ e ≥ N, ∑ i ∈ range m, q i * (a i e : ℚ) = 0 := by
  obtain ⟨D,hD,z,hz⟩ := denominators m q
  obtain ⟨hc,hv⟩ := combine b m a z hb ha
  let c := fun e => ∑ i ∈ range m, z i * a i e
  have h₁ : value b c = D * ∑ i ∈ range m, (q i:ℝ)*value b (a i) := by
    rw [hv,mul_sum]
    apply sum_congr rfl
    intro i hi
    have ht := congrArg (fun x : ℚ => (x:ℝ)) (hz i hi)
    push_cast at ht
    rw [ht,mul_assoc]
  have h₂ : ∀ e, c e = 0 ↔ ∑ i ∈ range m, q i * (a i e : ℚ) = 0 := by
    intro e
    have h : (c e:ℚ) = D * ∑ i ∈ range m, q i * (a i e : ℚ) := by
      unfold c;rw [Int.cast_sum,mul_sum]
      exact sum_congr rfl (fun i hi => by rw [Int.cast_mul,hz i hi,mul_assoc])
    rw [← Int.cast_eq_zero (α := ℚ),h,mul_eq_zero]
    simp [hD]
  constructor
  · rintro ⟨r,hr⟩
    have hf := (rational_iff b c hb hc).mp ⟨D*r,by rw [h₁,hr];push_cast;rfl⟩
    obtain ⟨N,hN⟩ := hf.bddAbove
    refine ⟨N+1,fun e he => (h₂ e).mp ?_⟩
    by_contra hh
    exact (Nat.not_le_of_gt he) (hN (show e ∈ {e | c e ≠ 0} from hh))
  · rintro ⟨N,hN⟩
    have hf : {e | c e ≠ 0}.Finite := (Set.finite_Iio N).subset (fun e he =>
      lt_of_not_ge (fun h => he ((h₂ e).mpr (hN e h))))
    obtain ⟨r,hr⟩ := (rational_iff b c hb hc).mpr hf
    refine ⟨r/D,?_⟩
    rw [h₁] at hr
    push_cast
    exact (eq_div_iff (by exact_mod_cast hD : (D:ℝ) ≠ 0)).mpr ((mul_comm ..).trans hr)

end SparseLambert
