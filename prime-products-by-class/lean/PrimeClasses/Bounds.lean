module

public import PrimeClasses.Weights

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def mass (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) := ∑ j ∈ I, |(z j:ℝ)|

omit [Fintype ι] in
theorem mass_nn (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) : 0 ≤ mass I z :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem basic (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (x : ι → ℕ) (A : ℝ)
    (h : ∀ j ∈ I, z j ≠ 0 → (ways j x:ℝ) ≤ A) :
    |(form I z x:ℝ)| ≤ mass I z * A := by
  rw [form,Int.cast_sum,mass,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
  by_cases hz : z j = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (h j hj hz) (abs_nonneg _)

theorem ways_le (j x : ι → ℕ) (v : ι → ℝ) (h : ∀ i, (x i:ℝ) ≤ v i) :
    (ways j x:ℝ) ≤ ∏ i, (v i)^(j i) := by
  rw [ways,Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  exact (show ((x i).choose (j i):ℝ) ≤ (x i:ℝ)^j i by exact_mod_cast Nat.choose_le_pow _ _).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (h i) _)

theorem form_bound (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (d : ℕ) (x : ι → ℕ) (N : ℝ)
    (hd : ∀ j ∈ I, deg j ≤ d) (hn : ∀ i, (x i:ℝ) ≤ N) (hp : 1 ≤ N) :
    |(form I z x:ℝ)| ≤ mass I z * N^d := by
  refine basic _ _ _ _ fun j hj _ => (ways_le j x (fun _ => N) hn).trans ?_
  rw [prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hp (hd j hj)

def slack (a : ι → ℕ) : ℝ := ∏ i, (2:ℝ)^(a i) * (a i).factorial

theorem slack_one (a : ι → ℕ) : 1 ≤ slack a :=
  one_le_prod₀ fun i _ => one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (by exact_mod_cast Nat.factorial_pos _)

structure Tuned (w a x : ι → ℕ) (T : ℕ) : Prop where
  fixed : ∀ i, w i = 0 → x i = a i
  low : ∀ i, 0 < w i → T^w i ≤ x i
  high : ∀ i, 0 < w i → x i ≤ T^w i + T

variable {w a x : ι → ℕ} {T : ℕ}

theorem coord (j : ι → ℕ) (i : ι) : j i ≤ deg j :=
  single_le_sum (f:=j) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem Tuned.major (h : Tuned w a x T) (j : ι → ℕ) :
    (ways j x:ℝ) ≤ ((deg a:ℝ)+2)^deg j * (T:ℝ)^wt w j := by
  have hn (i) : (x i:ℝ) ≤ ((deg a:ℝ)+2)*(T:ℝ)^w i := by
    have h' : x i ≤ (deg a+2)*T^w i := by
      rcases Nat.eq_zero_or_pos (w i) with hi|hi
      · rw [h.fixed i hi,hi,pow_zero,mul_one]
        exact (coord a i).trans (by omega)
      have := Nat.le_self_pow hi.ne' T
      nlinarith [h.high i hi]
    exact_mod_cast h'
  refine (ways_le _ _ _ hn).trans_eq ?_
  simp only [mul_pow,prod_mul_distrib,← pow_mul,deg,wt,prod_pow_eq_pow_sum]

theorem Tuned.minor (h : Tuned w a x T) (ht : 2*deg a ≤ T) :
    (T:ℝ)^wt w a ≤ slack a * (ways a x:ℝ) := by
  rw [slack,ways,Nat.cast_prod,← prod_mul_distrib,wt,← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rcases Nat.eq_zero_or_pos (w i) with hi|hi
  · rw [hi,zero_mul,pow_zero,h.fixed i hi,Nat.choose_self,Nat.cast_one,mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by exact_mod_cast Nat.factorial_pos _)
  have hn : T^w i ≤ 2*(x i+1-a i) := by
    have := Nat.le_self_pow hi.ne' T
    have := h.low i hi
    have := coord a i
    omega
  have hv : (T:ℝ)^w i ≤ 2*((x i+1-a i:ℕ):ℝ) := by exact_mod_cast hn
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) hv _).trans ?_
  rw [mul_pow,mul_assoc]
  have hf : (0:ℝ) < (a i).factorial := by exact_mod_cast Nat.factorial_pos _
  have hc := (div_le_iff₀ hf).mp (Nat.pow_le_choose (α:=ℝ) (a i) (x i))
  rw [mul_comm] at hc
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end PrimeClasses
