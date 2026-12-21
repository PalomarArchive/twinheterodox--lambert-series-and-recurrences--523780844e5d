module

public import FormPrimes.Power.Combinations

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular

structure Upper (x y : ℝ) (k : ℕ) : Prop where
  nn : 0 ≤ y
  bound : y ≤ x^k

namespace Upper
variable {x y z : ℝ} {i j : ℕ}

theorem unit (h : 0 ≤ x) : Upper x x 1 := ⟨h,by rw [pow_one]⟩

theorem num (h : 2 ≤ x) : Upper x 2 1 := ⟨by norm_num,by rw [pow_one];exact h⟩

theorem nat (h : (i:ℝ) ≤ x) : Upper x i 1 := ⟨Nat.cast_nonneg _,by rw [pow_one];exact h⟩

theorem mul (a : Upper x y i) (b : Upper x z j) : Upper x (y*z) (i+j) :=
  ⟨mul_nonneg a.nn b.nn,by rw [pow_add];exact mul_le_mul a.bound b.bound b.nn (a.nn.trans a.bound)⟩

theorem pow (a : Upper x y i) (n : ℕ) : Upper x (y^n) (i*n) :=
  ⟨pow_nonneg a.nn n,by rw [pow_mul];exact pow_le_pow_left₀ a.nn a.bound _⟩

theorem le (a : Upper x y i) (h : 1 ≤ x) (hj : i ≤ j) : y ≤ x^j :=
  a.bound.trans (pow_le_pow_right₀ h hj)

theorem lt (a : Upper x y i) (h : 1 < x) (hj : i < j) : y < x^j :=
  a.bound.trans_lt (pow_lt_pow_right₀ h hj)

theorem weaken (a : Upper x y i) (h : 1 ≤ x) (hj : i ≤ j) : Upper x y j :=
  ⟨a.nn,a.le h hj⟩

theorem add (a : Upper x y i) (b : Upper x z j) (h : 2 ≤ x) :
    Upper x (y+z) (i+j+1) := by
  have hx := one_lt_two.le.trans h
  refine ⟨add_nonneg a.nn b.nn,?_⟩
  rw [pow_succ']
  have h1 := a.le hx (Nat.le_add_right i j)
  have h2 := b.le hx (Nat.le_add_left j i)
  nlinarith [a.nn]

theorem succ (a : Upper x y i) (h : 2 ≤ x) : Upper x (y+1) (i+1) := by
  have h1 := one_le_pow₀ (n:=i) (one_lt_two.le.trans h)
  refine ⟨add_nonneg a.nn zero_le_one,?_⟩
  rw [pow_succ']
  nlinarith [a.bound]

end Upper

open Real
def yard (Z : ℝ) (n : ℕ) := exp (log Z / (10000000*n))

theorem yard_size {Z : ℝ} {n : ℕ} (hz : 0 < Z) (hn : 0 < n) :
    yard Z n^(10000000*n) = Z := by
  rw [yard,← exp_nat_mul]
  push_cast
  rwa [mul_div_cancel₀ _ (by positivity),exp_log]

theorem yard_fourth {Z : ℝ} {n : ℕ} (hn : 0 < n) :
    fourth Z = yard Z n^(125*n) := by
  rw [fourth,lowLimit,← exp_mul,yard,← exp_nat_mul]
  push_cast
  congr 1
  field_simp
  ring

theorem yard_sqrt {Z : ℝ} {n : ℕ} (hz : 0 < Z) (hn : 0 < n) :
    √Z = yard Z n^(5000000*n) := by
  have hx : 0 < yard Z n := exp_pos _
  rw [← sqrt_sq (pow_nonneg hx.le (5000000*n)),← pow_mul,
    show 5000000*n*2 = 10000000*n by ring,yard_size hz hn]

end Modular

end PowerClasses
