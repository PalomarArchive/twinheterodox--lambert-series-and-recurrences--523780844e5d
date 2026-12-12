module
-- Adapted from twinheterodox/dirichlet-series at baff58e, even-beta-independence (Apache-2.0).

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/-! The simultaneous approximation step used to obtain a weak-rank
linear-independence criterion over the rationals. -/

namespace HigherLucas

/-- The pigeonhole argument in a unit cube gives one small common
denominator for an arbitrary finite family of real numbers. -/
theorem simultaneous_approximation {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ Fintype.card ι ∧
      ∃ p : ι → ℤ, ∀ i, |(q : ℝ) * θ i - (p i : ℝ)| < 1 / (Q : ℝ) := by
  classical
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let N := Q ^ Fintype.card ι
  let bucket (a : Fin (N + 1)) (i : ι) : Fin Q :=
    ⟨⌊(Q : ℝ) * Int.fract ((a.val : ℝ) * θ i)⌋₊,
      (Nat.floor_lt (mul_nonneg hQ'.le (Int.fract_nonneg _))).2 (by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((a.val : ℝ) * θ i)) hQ')⟩
  have hcard : Fintype.card (ι → Fin Q) < Fintype.card (Fin (N + 1)) := by
    simp [N]
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  obtain ⟨a, b, hab, hbucket⟩ : ∃ a b : Fin (N + 1), a.val < b.val ∧ bucket a = bucket b := by
    have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨u, v, h, heq⟩
    · exact ⟨v, u, h, heq.symm⟩
  let q := b.val - a.val
  have hb := b.isLt
  refine ⟨q, by dsimp [q]; omega, by dsimp [q]; omega,
    fun i ↦ ⌊(b.val : ℝ) * θ i⌋ - ⌊(a.val : ℝ) * θ i⌋, ?_⟩
  intro i
  let x := Int.fract ((a.val : ℝ) * θ i)
  let y := Int.fract ((b.val : ℝ) * θ i)
  have hfloor : ⌊(Q : ℝ) * x⌋₊ = ⌊(Q : ℝ) * y⌋₊ :=
    congrArg Fin.val (congrFun hbucket i)
  have hxl := Nat.floor_le (mul_nonneg hQ'.le (Int.fract_nonneg ((a.val : ℝ) * θ i)))
  have hyl := Nat.floor_le (mul_nonneg hQ'.le (Int.fract_nonneg ((b.val : ℝ) * θ i)))
  have hxu := Nat.lt_floor_add_one ((Q : ℝ) * x)
  have hyu := Nat.lt_floor_add_one ((Q : ℝ) * y)
  change (⌊(Q : ℝ) * x⌋₊ : ℝ) ≤ (Q : ℝ) * x at hxl
  change (⌊(Q : ℝ) * y⌋₊ : ℝ) ≤ (Q : ℝ) * y at hyl
  rw [hfloor] at hxl hxu
  have hdiff : |(Q : ℝ) * y - (Q : ℝ) * x| < 1 := by
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [← mul_sub, abs_mul, abs_of_pos hQ'] at hdiff
  have hvalue : (q : ℝ) * θ i -
      ((⌊(b.val : ℝ) * θ i⌋ - ⌊(a.val : ℝ) * θ i⌋ : ℤ) : ℝ) = y - x := by
    change (((b.val - a.val : ℕ) : ℝ) * θ i - _) =
      ((b.val : ℝ) * θ i - (⌊(b.val : ℝ) * θ i⌋ : ℝ)) -
        ((a.val : ℝ) * θ i - (⌊(a.val : ℝ) * θ i⌋ : ℝ))
    rw [Nat.cast_sub hab.le, Int.cast_sub]
    ring
  rw [hvalue]
  exact (lt_div_iff₀ hQ').2 (by simpa only [mul_comm] using hdiff)

/-- A denominator-cleared coordinate system with the constant coordinate
distinguished. The other basis values are indexed by `β`. -/
structure IntegerCoordinates {ι β : Type*} [Fintype β] (θ : ι → ℝ) (zero : ι) where
  denominator : ℕ
  pos : 0 < denominator
  basisValues : β → ℝ
  constant : ι → ℤ
  coeff : ι → β → ℤ
  value_eq : ∀ i, (denominator : ℝ) * θ i =
    (constant i : ℝ) + ∑ j, (coeff i j : ℝ) * basisValues j
  constant_zero : constant zero = denominator
  coeff_zero : ∀ j, coeff zero j = 0

end HigherLucas
