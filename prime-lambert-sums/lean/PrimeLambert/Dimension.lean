module

public import PrimeLambert.Weights
public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
noncomputable section
namespace PrimeLambert
open Finset Real

theorem independent_classes (d : ℕ) (hd : 0 < d) :
    LinearIndepOn ℚ (classSum d) (reduced d) := by
  rw [linearIndepOn_finset_iff]
  intro c he
  exact (classes d hd c 0 (by simpa [Rat.smul_def] using he)).1

theorem binary_count (k : ℕ) :
    (reduced (2^(k+1))).card = 2^k ∧
    LinearIndepOn ℚ (classSum (2^(k+1))) (reduced (2^(k+1))) := by
  refine ⟨?_,independent_classes _ (by positivity)⟩
  have he (d : ℕ) : (reduced d).card = d.totient := by
    rw [Nat.totient_eq_card_coprime]
    unfold reduced
    congr 1
    ext a
    simp only [mem_filter]
    rw [Nat.coprime_comm]
  rw [he, Nat.totient_prime_pow_succ Nat.prime_two]
  simp

/-- No finite-dimensional rational subspace contains all the reduced class sums. -/
theorem infinite_dimension (U : Submodule ℚ ℝ)
    (hu : ∀ d : ℕ, 2 ≤ d → ∀ a ∈ reduced d, classSum d a ∈ U) :
    ¬ Module.Finite ℚ U := by
  intro hf
  let k := Module.finrank ℚ U
  let d : ℕ := 2^(k+1)
  have hd : 2 ≤ d := by
    unfold d
    rw [pow_succ]
    have : 0 < 2^k := by positivity
    omega
  let v : ↥(reduced d) → U := fun a => ⟨classSum d a, hu d hd a a.property⟩
  have hi : LinearIndependent ℚ v :=
    LinearIndependent.of_comp U.subtype (binary_count k).2
  have hc := hi.fintype_card_le_finrank
  rw [Fintype.card_coe, show (reduced d).card = 2^k from (binary_count k).1] at hc
  exact (Nat.lt_two_pow_self (n := k)).not_ge hc

end PrimeLambert
