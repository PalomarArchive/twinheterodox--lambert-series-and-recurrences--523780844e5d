module

public import FormPrimes.Power.Survival

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular

open Sieve UnitsPower DirichletCharacter Real
variable {d f m D : ℕ}

def toll (d f : ℕ) : ℝ :=
  ∑ m ∈ f.divisors with m ∣ d, 1 / √(↑(f/m:ℕ):ℝ)

theorem toll_nn (d f : ℕ) : 0 ≤ toll d f := sum_nonneg fun _ _ => by positivity

theorem toll_ge (hd : m ∣ d) (hm : 0 < m) (hf : 0 < f) : 1 / √f ≤ toll d (m*f) := by
  have he : m ∈ (m*f).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right ..,by positivity⟩
  have hh : m*f/m = f := Nat.mul_div_cancel_left _ hm
  unfold toll
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_filter.mpr ⟨he,hd⟩))
  rw [hh]

theorem toll_sum {E U : Finset ℕ} {a C : ℝ} (h : Closed E)
    (hp : ∀ p ∈ U, Nat.Prime p) (he : ∀ d ∈ E, d.primeFactors ⊆ U)
    (ha : 1 ≤ a)
    (hw : ∑ m ∈ f.divisors, (weight a m / m) / √(↑(f/m:ℕ):ℝ) ≤ C/(f:ℝ)^(1/4:ℝ)) :
    ∑ d ∈ E, weight a d / d * toll d f ≤
      C/(f:ℝ)^(1/4:ℝ)*exp ((a+1)*harmonic U) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (exp_pos _).le)
  simp only [toll,mul_sum,sum_filter,mul_ite,mul_zero]
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [← sum_filter,← sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (h.weighted_multiples hp he ha (Nat.pos_of_mem_divisors hm)) (by positivity)) ?_
  apply le_of_eq
  ring

variable [NeZero d]

def localC (s : Finset (ZMod d)) (χ : DC d) := (∑ a ∈ s, χ a⁻¹) / (d.totient:ℂ)

theorem localC_eval (s : Finset (ZMod d)) (hs : ∀ a ∈ s, IsUnit a) (n : ℕ) :
    (mark ((n:ZMod d) ∈ s):ℂ) = ∑ χ : DC d, localC s χ * χ n := by
  have hφ : (d.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  simp only [localC,div_mul_eq_mul_div,sum_mul]
  rw [← sum_div,sum_comm]
  have hh (a : ZMod d) (ha : a ∈ s) := sum_char_inv_mul_char_eq ℂ (hs _ ha) (n:ZMod d)
  rw [sum_congr rfl hh]
  by_cases hh' : (n:ZMod d) ∈ s <;> simp [hh',hφ]

theorem localC_bound (hD : 0 < D) (a : ZMod d) (χ : DC d) :
    ‖localC (fiber D a) χ‖ ≤ weight (4*D) d / d := by
  rw [localC,norm_div,Complex.norm_natCast]
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (UnitsPower.price hD a)
  exact (norm_sum_le ..).trans ((sum_le_sum fun b _ => norm_le_one χ b⁻¹).trans_eq (by simp))

end Modular

end PowerClasses
