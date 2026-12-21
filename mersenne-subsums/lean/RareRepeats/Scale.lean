module

public import RareRepeats.Columns

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial

variable {f : ℕ → ℕ} {N k j L : ℕ} {e : Bool} {α : ℝ}

def whole (f : ℕ → ℕ) (L k : ℕ) (e : Bool) (y : ℕ) : ℤ :=
  load f 1 L y + if e then 0 else 2^(y-k)

theorem whole_step (f : ℕ → ℕ) (L : ℕ) (e : Bool) {k y : ℕ} (h : k ≤ y) :
    whole f L k e (y+1) = 2*whole f L k e y + column f 1 L (y+1) := by
  unfold whole
  rw [step_load,show y+1-k=y-k+1 by omega,pow_succ]
  split <;> ring

theorem Failed.amount (h : Failed N k j e α f) (hl : j ≤ L) :
    value f j = ∑ i ∈ Icc 1 L, (f i : ℝ) * w i := by
  refine sum_subset ?_ ?_
  · intro i hi
    rw [mem_Icc]
    have := mem_Ioc.mp hi
    omega
  intro i hi hj
  rw [mem_Icc] at hi
  rw [mem_Ioc] at hj
  rw [h.high i (by omega), Nat.cast_zero, zero_mul]

theorem Failed.scaled (h : Failed N k j e α f) (hl : j ≤ L)
    {y : ℕ} (hy : k ≤ y) :
    (2:ℝ)^y * (value f j + bit e k) = whole f L k e y + resid f 1 L y := by
  rw [mul_add,h.amount hl,decomp _ _ _ _ (by decide)]
  unfold bit whole
  split
  · push_cast; ring
  · push_cast
    have hu : 2^y * q k = (2:ℝ)^(y-k) := by
      rw [qi,← mul_div_assoc,mul_one,div_eq_iff (by positivity),←pow_add,Nat.sub_add_cancel hy]
    rw [hu]
    ring

theorem Failed.center (h : Failed N k j e α f) (hl : j ≤ L)
    {y : ℕ} (hy : k ≤ y) (hy' : y ≤ 2*j) :
    let a := (2:ℝ)^y * (R N + α)
    a - 2*L ≤ (whole f L k e y : ℝ) ∧ (whole f L k e y : ℝ) ≤ a + 2 := by
  have s := h.scaled hl hy
  obtain ⟨r,r'⟩ := range_resid L y (by decide : 0 < 1) h.cap
  have lower := mul_le_mul_of_nonneg_left h.lower (show 0 ≤ (2:ℝ)^y by positivity)
  have upper := mul_lt_mul_of_pos_left h.upper (show 0 < (2:ℝ)^y by positivity)
  have hh := mul_le_mul_of_nonneg_left (qm hy') (show 0 ≤ (2:ℝ)^y by positivity)
  have hi : 2^y * q y = 1 := by rw [qi]; field_simp
  dsimp
  constructor <;> linarith

end Trial
end RareRepeats
