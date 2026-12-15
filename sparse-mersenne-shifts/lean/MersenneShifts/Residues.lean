module
public import MersenneShifts.Standard
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

theorem delta_poly {n : ℕ} (hn : 5 ≤ n) :
    0 ≤ correction n - (3*z n^2 + 15*z n^3) ∧
    correction n - (3*z n^2 + 15*z n^3) ≤ 80*z n^4 := by
  have h := factor_bounds hn
  have hp := zp n
  have hq : 0 < (1-z n)*(1-4*z n) := by
    have := tiny_z hn
    exact mul_pos (by linarith) (by linarith)
  have he : gainFactor n - (1+5*z n) = (21-20*z n)*z n^2*gainFactor n := by
    have e : gainFactor n * ((1-z n)*(1-4*z n)) = 1 := div_mul_cancel₀ _ hq.ne'
    linarith [congrArg (fun w => w * (1+5*z n)) e]
  have hc : (21-20*z n) * gainFactor n ≤ 21 * (5/4) := by
    have : 0 ≤ gainFactor n := by linarith [h.1]
    exact mul_le_mul (by linarith) h.2 this (by norm_num)
  have hl := mul_le_mul_of_nonneg_right h.1 (sq_nonneg (z n))
  have hu := mul_le_mul_of_nonneg_right hc (pow_pos hp 4).le
  unfold correction
  push_cast
  rw [(four hn).2]
  constructor <;> linarith [congrArg (fun x => x * z n^2) he, pow_pos hp 4]

theorem delta_short {n : ℕ} (hn : 12 ≤ n) :
    3*z n^2 < correction n ∧ correction n < 301/100*z n^2 ∧
    ordinary n - tail n < 17/25*z n^2 := by
  have hs : z n ≤ 1/4096 := by have := za hn; norm_num [z] at this; exact this
  have hz := zp n
  have hp := sq_pos_of_pos hz
  obtain ⟨hl,hu⟩ := delta_poly (by omega : 5 ≤ n)
  have h1 := mul_le_mul_of_nonneg_right hs hp.le
  have h2 := mul_le_mul_of_nonneg_right hs (pow_pos hz 3).le
  have he : ordinary n < z n + 101/100*z n^2 := by
    rw [ord_eq (by omega), div_lt_iff₀ (by linarith : 0 < 1-z n)]
    linarith
  exact ⟨by linarith [pow_pos hz 3],by linarith,by linarith [(tail_bounds n).1]⟩

theorem split_four (i j : ℕ) :
    (4:ℝ)^i / 4^j = 4^(i-j) / 4^(j-i) := by
  rcases le_total j i with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,div_one,eq_comm,eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel h]
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,div_eq_div_iff (by positivity) (by positivity),
      ← pow_add,Nat.add_sub_of_le h,one_mul]

/-- The leading terms cannot fall in the open interval (2,15/4) modulo 16.
The even starting position lets us work in powers of four. -/
theorem barred {s t : ℕ} (hs : 6 ≤ s) (ht : 2*s < t) :
    ∃ k : ℕ, let r : ℝ := 3*4^(t-2*s) + 15*(4^t / 4^(3*s)) - 16*k
             (0 ≤ r ∧ r ≤ 2) ∨ (15/4 ≤ r ∧ r ≤ 16) := by
  have hpow {i j : ℕ} (h : i+2 ≤ j) :
      (0:ℝ) ≤ 15*(4^i/4^j) ∧ (15:ℝ)*(4^i/4^j) ≤ 1 := by
    refine ⟨by positivity,?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity),one_mul]
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h
    rw [pow_add] at hh
    linarith [show (0:ℝ) < 4^i by positivity]
  by_cases h1 : t = 2*s+1
  · have hh := hpow (show t+2 ≤ 3*s by omega)
    refine ⟨0,Or.inr ?_⟩
    rw [show t-2*s = 1 by omega]
    push_cast
    constructor <;> linarith
  let b := 3*4^(t-2*s-2)
  have he : (3:ℝ)*4^(t-2*s) = 16*(b:ℝ) := by
    unfold b
    push_cast
    rw [show (4:ℝ)^(t-2*s) = 4^(t-2*s-2) * 4^2 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
    ring
  rw [he]
  by_cases h2 : t+2 ≤ 3*s
  · exact ⟨b,Or.inl (by have := hpow h2; constructor <;> linarith)⟩
  rw [split_four]
  by_cases h3 : t+1 = 3*s
  · refine ⟨b,Or.inr ?_⟩
    rw [show t-3*s=0 by omega,show 3*s-t=1 by omega]
    constructor <;> linarith
  rw [show 3*s-t = 0 by omega,pow_zero,div_one]
  by_cases h4 : t = 3*s
  · refine ⟨b,Or.inr ?_⟩
    rw [show t-3*s=0 by omega]
    constructor <;> linarith
  by_cases h5 : t = 3*s+1
  · refine ⟨b+3,Or.inr ?_⟩
    rw [show t-3*s=1 by omega]
    push_cast
    constructor <;> linarith
  refine ⟨b+15*4^(t-3*s-2),Or.inl ?_⟩
  push_cast
  rw [show (4:ℝ)^(t-3*s) = 4^(t-3*s-2) * 4^2 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
  constructor <;> linarith

end MersenneShifts.Stages
