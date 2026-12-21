module

public import RareRepeats.Distinguish

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open RareRepeats.Path

def oneAt (x : ℝ) (i : ℕ) : Bool := decide (Odd ⌊((2:ℕ):ℝ)^i * x⌋)

def SparseDigits (L : ℕ → Prop) (x : ℝ) :=
  Rare (oneAt x) ∧ ∃ h, ∀ i, h < i → oneAt x i = true → L i

structure Expansion (x : ℝ) (b : ℕ → Bool) (h : ℕ) : Prop where
  empty : ∀ i ≤ h, b i = false
  endless : Endless b
  gap : Desert b
  mesh : Clears (2^h) x

namespace Expansion
variable {x : ℝ} {b : ℕ → Bool} {h : ℕ} (v : Expansion x b h)

include v
theorem stage (i : ℕ) (hi : h ≤ i) : Clears (2^i) (x + tab q b i) := by
  induction i, hi using Nat.le_induction with
  | base =>
    have he : tab q b h = 0 := by
      unfold tab cost
      refine sum_eq_zero fun j hj => ?_
      simp [Path.take,v.empty j (mem_Ioc.mp hj).2]
    rw [he,add_zero]
    exact v.mesh
  | succ i _ ih =>
    obtain ⟨z,hz⟩ := ih
    have ht : tab q b (i+1) = tab q b i + Path.take q b (i+1) := by
      unfold tab;rw [cost_join _ (Nat.zero_le i) (Nat.le_succ _),cost_one]
    refine ⟨2*z+(if b (i+1) then 1 else 0),?_⟩
    rw [ht,←add_assoc,mul_add]
    push_cast at hz ⊢
    rw [pow_succ, mul_comm _ (2:ℝ), mul_assoc, hz]
    by_cases hb : b (i+1) = true
    · simp only [Path.take,hb,↓reduceIte,qi]
      rw [pow_succ]
      field_simp
    · simp [Path.take,hb]

theorem error (i : ℕ) : 0 < total q b - tab q b i ∧ total q b - tab q b i < q i :=
  ⟨(tail_est weight_q qsum (v.empty 0 (Nat.zero_le _)) v.endless i).1,
    strict_tail (v.empty 0 (Nat.zero_le _)) v.gap i⟩

theorem digit_eq (i : ℕ) (hi : h < i) : oneAt (x+total q b) i = b i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨z,hz⟩ := v.stage i (by omega)
  push_cast at hz
  have ht : tab q b (i+1) = tab q b i + Path.take q b (i+1) := by
    unfold tab;rw [cost_join _ (Nat.zero_le i) (Nat.le_succ _),cost_one]
  have hp : (2:ℝ)^(i+1) * Path.take q b (i+1) = if b (i+1) then 1 else 0 := by
    by_cases hb : b (i+1) = true <;> simp [Path.take,hb,qi]
  let y : ℤ := 2*z+(if b (i+1) then 1 else 0)
  have hy : (2:ℝ)^(i+1)*(x+tab q b (i+1)) = y := by
    rw [ht,←add_assoc,mul_add,hp,pow_succ,mul_comm _ (2:ℝ),mul_assoc,hz]
    simp [y]
  obtain ⟨hl,hu⟩ := v.error (i+1)
  rw [qi,lt_div_iff₀ (by positivity)] at hu
  have he : ⌊(2:ℝ)^(i+1)*(x+total q b)⌋ = y := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [←hy]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [←hy]
      linarith
  rw [oneAt,Nat.cast_ofNat,he]
  by_cases hb : b (i+1) = true <;> simp [y,hb]

end Expansion
end RareRepeats
