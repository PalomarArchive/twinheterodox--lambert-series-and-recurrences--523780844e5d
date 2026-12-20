module

public import ReciprocalMass.Record
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical Topology

/-- Fixed high moments of the number of divisors grow at most linearly. -/
theorem divisor_moment (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (#n.divisors:ℝ)^N ≤ C * (n:ℝ) + C := by
  let L := 1 + price N
  have hL : 1 ≤ L := le_add_of_nonneg_right (price_nn _)
  let cost (p : ℕ) := if p < 2^N then L else 1
  have hcost (p : ℕ) : 1 ≤ cost p := by unfold cost; split <;> first | assumption | exact le_rfl
  have h0 (p : ℕ) : 0 ≤ cost p := zero_le_one.trans (hcost _)
  have h (k p : ℕ) (hp : p.Prime) :
      (((k+1:ℕ):ℝ)^N) ≤ cost p * (p:ℝ)^k := by
    unfold cost
    split
    next hlt =>
      have he := (price_sum N).summable.le_tsum k (fun _ _ => by positivity)
      rw [(price_sum N).tsum_eq,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at he
      rw [Nat.cast_add,Nat.cast_one]
      exact he.trans (mul_le_mul (by unfold L; linarith)
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) _) (by positivity)
          (zero_le_one.trans hL))
    next hge =>
      rw [one_mul]
      have he : (k+1)^N ≤ p^k := by
        calc
          _ ≤ (2^k)^N := Nat.pow_le_pow_left Nat.lt_two_pow_self _
          _ = (2^N)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
          _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt hge) _
      exact_mod_cast he
  let C := ∏ p ∈ range (2^N), cost p
  have hC : 1 ≤ C := one_le_prod₀ (fun p _ => hcost p)
  refine ⟨C,hC,fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simp only [Nat.divisors_zero, card_empty,Nat.cast_zero,mul_zero,zero_add]
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans hC
  have hprod : ∏ p ∈ n.primeFactors, cost p ≤ C := by
    calc
      _ = ∏ p ∈ n.primeFactors.filter (· < 2^N), cost p :=
        (prod_subset (filter_subset _ _) fun p hp hpn => by
          have ht : ¬ p < 2^N := fun h => hpn (mem_filter.mpr ⟨hp,h⟩)
          exact ite_eq_right ht).symm
      _ ≤ C := prod_le_prod_of_subset_of_one_le₀
        (fun p hp => mem_range.mpr (mem_filter.mp hp).2) (fun p _ => h0 _) (fun p _ _ => hcost p)
  rw [Nat.card_divisors hn,Nat.cast_prod,← prod_pow]
  refine le_trans (prod_le_prod₀ (fun p _ => by positivity)
    (fun p hp => h (n.factorization p) p (Nat.mem_primeFactors.mp hp).1)) ?_
  have he : ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p = n := by
    exact_mod_cast (show ∏ p ∈ n.primeFactors, p^n.factorization p = n from
      Nat.prod_factorization_pow_eq_self hn)
  rw [prod_mul_distrib,he]
  exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans
    (le_add_of_nonneg_right (by linarith))

theorem digit_size {a : ℕ → ℤ} {C : ℕ} (h : ∀ m, |a m| ≤ C) (d : ℕ) :
    |(contribution a d:ℝ)| ≤ (C:ℝ) * #d.divisors := by
  rw [contribution, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_comm] using sum_le_sum (s := d.divisors)
    (fun m _ => show |(a m:ℝ)| ≤ (C:ℝ) by exact_mod_cast h m)

theorem divisor_growth :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n s : ℕ), (n:ℝ) ≤ exp (60*s) →
      (#n.divisors:ℝ) ≤ K * exp (s/2) := by
  obtain ⟨C,hC,h⟩ := divisor_moment 120
  have hp : 1 ≤ 2*C := by linarith
  refine ⟨2*C,hp, fun n s hn => ?_⟩
  have he : 1 ≤ exp (60 * s) := one_le_exp (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by have := zero_lt_one.trans_le hp; positivity)
    (by decide : (120:ℕ) ≠ 0)).mp
  rw [mul_pow,← Real.exp_nat_mul,show ↑(120:ℕ)*((s:ℝ)/2) = 60*s by push_cast; ring]
  refine (h n).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hp (by decide : (120:ℕ) ≠ 0)) (exp_pos _).le))
  nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ C by linarith),
    mul_le_mul_of_nonneg_left he (show 0 ≤ C by linarith)]

def rho : ℝ := exp (1/2) / 2

theorem rho_pos : 0 < rho := by unfold rho; positivity

theorem rho_lt : rho < 1 := by
  rw [rho,div_lt_one (by norm_num),← lt_log_iff_exp_lt (by norm_num)]
  linarith [log_two_gt_d9]

theorem geometric_digit {a : ℕ → ℤ} {C b m : ℕ} (h : ∀ d, |a d| ≤ C) (hb : 2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d s : ℕ), (d:ℝ) ≤ exp (60*s) →
      |(contribution a d:ℝ) / (b:ℝ)^(m+s)| ≤ K * rho^s := by
  obtain ⟨K,hK,hg⟩ := divisor_growth
  have hk := zero_lt_one.trans_le hK
  refine ⟨(C+1)*K,by positivity,fun d s hd => ?_⟩
  have h2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hden := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 s).trans
    (pow_le_pow_right₀ (by linarith) (show s ≤ m+s by omega))
  rw [abs_div,abs_of_pos (by positivity : 0 < (b:ℝ)^(m+s)),rho,div_pow,← mul_div_assoc,
    ← exp_nat_mul,show (s:ℝ)*(1/2) = s/2 by ring,mul_assoc]
  refine div_le_div₀ (by positivity) ?_ (by positivity) hden
  exact (digit_size h d).trans (mul_le_mul (by linarith) (hg _ _ hd) (by positivity) (by positivity))

end ReciprocalMass
