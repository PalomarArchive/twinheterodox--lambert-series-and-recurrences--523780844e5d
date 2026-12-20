module

public import ReciprocalMass.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open scoped Classical
namespace ReciprocalMass
open Finset Real Filter

/-- Positive members of A through the real cutoff x. -/
def through (A : ℕ → Prop) (x : ℝ) := (Icc 1 ⌊x⌋₊).filter A

def mass (A : ℕ → Prop) (x : ℝ) := ∑ d ∈ through A x, (1:ℝ) / d

/-- The composite example of Section 2, without the optional extra primes. -/
def logBlocks (d : ℕ) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ k ∣ d ∧ (k:ℝ) ≤ log d ∧ log d < (k:ℝ)+1

theorem mem_through {d : ℕ} {A : ℕ → Prop} {x : ℝ} (hx : 0 ≤ x) :
    d ∈ through A x ↔ 0 < d ∧ (d:ℝ) ≤ x ∧ A d := by
  simp only [through,mem_filter,mem_Icc,Nat.le_floor_iff hx]
  tauto

theorem mass_mono {A B : ℕ → Prop} {x y : ℝ} (h : ∀ d, A d → B d) (hxy : x ≤ y) :
    mass A x ≤ mass B y := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro d hd
  simp only [through,mem_filter,mem_Icc] at hd ⊢
  exact ⟨⟨hd.1.1,hd.1.2.trans (Nat.floor_mono hxy)⟩,h d hd.2⟩

theorem composite (d : ℕ) (h : logBlocks d) : 1 < d ∧ ¬ d.Prime := by
  obtain ⟨k,hk,hd,hl,_⟩ := h
  have hd0 : 0 < d := by
    by_contra! he
    rw [show d = 0 by omega, Nat.cast_zero, log_zero] at hl
    exact (by omega : ¬ k ≤ 0) (by exact_mod_cast hl)
  have hkd : k < d := by
    exact_mod_cast (hl.trans_lt ((log_le_sub_one_of_pos
      (show 0 < (d:ℝ) by positivity)).trans_lt (sub_lt_self (d:ℝ) zero_lt_one)))
  refine ⟨by omega,fun hp => ?_⟩
  rcases (Nat.dvd_prime hp).mp hd with e|e <;> omega

namespace Example

def slice (k : ℕ) (y : ℝ) : Finset ℕ :=
  (Ico ⌈exp k / k⌉₊ ⌈y / k⌉₊).image (fun m : ℕ => k*m)

theorem mem_slice {k d : ℕ} {y : ℝ} (hk : 0 < k) :
    d ∈ slice k y ↔ k ∣ d ∧ exp k ≤ d ∧ (d:ℝ) < y := by
  simp only [slice,mem_image,mem_Ico,Nat.ceil_le,Nat.lt_ceil]
  have hp : 0 < (k:ℝ) := by positivity
  constructor
  · rintro ⟨m,⟨ha,hb⟩,rfl⟩
    rw [Nat.cast_mul,mul_comm (k:ℝ)]
    exact ⟨dvd_mul_right _ _,(div_le_iff₀ hp).mp ha,(lt_div_iff₀ hp).mp hb⟩
  · rintro ⟨⟨m,rfl⟩,ha,hb⟩
    rw [Nat.cast_mul,mul_comm (k:ℝ)] at ha hb
    exact ⟨m,⟨(div_le_iff₀ hp).mpr ha,(lt_div_iff₀ hp).mpr hb⟩,rfl⟩

theorem card_slice (k : ℕ) (y : ℝ) (hk : 0 < k) (hy : exp k ≤ y) :
    |(#(slice k y):ℝ) - (y - exp k)/k| ≤ 1 := by
  have hp : 0 < (k:ℝ) := by positivity
  have h : ⌈exp k / k⌉₊ ≤ ⌈y / k⌉₊ := Nat.ceil_mono (by gcongr)
  rw [slice,card_image_of_injective _ (mul_right_injective₀ hk.ne'),Nat.card_Ico,
    Nat.cast_sub h,sub_div,abs_le]
  have hy0 := (exp_pos _).le.trans hy
  constructor <;> linarith [Nat.le_ceil (exp k/k), Nat.le_ceil (y/k),
    Nat.ceil_lt_add_one (show 0 ≤ exp k / k by positivity),
    Nat.ceil_lt_add_one (show 0 ≤ y / k by positivity)]

end Example
end ReciprocalMass
