module

public import FormPrimes.Power.ShiftSet

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


variable {P S U : Finset ℕ} {M D j k v t : ℕ} {Z : ℝ}

theorem PrimeProduct.up (h : PrimeProduct S v) (hs : S ⊆ P) :
    PrimeProduct P v := ⟨h.1,fun p pp hd => hs (h.2 p pp hd)⟩

theorem PrimeProduct.power (h : PrimeProduct S v) (j : ℕ) :
    PrimeProduct S (v^j) :=
  ⟨pow_pos h.1 j,fun p pp hd => h.2 p pp (pp.dvd_of_dvd_pow hd)⟩

theorem packet_upper (hp : P ⊆ window Z) : (packet P : ℝ) ≤ (2*Z)^P.card := by
  rw [packet,Nat.cast_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p h => (inWindow (hp h)).2.2)

namespace Match
variable (X : Match P M k)

def coeff (D : ℕ) (s : Bool) :=
  packet X.X^(D-1)*packet (if s then X.X else X.Y)

theorem coeff_left (hD : 0 < D) : X.coeff D true = packet X.X^D := by
  simp only [coeff,ite_true,← pow_succ,Nat.sub_add_cancel hD]

theorem left_pos (hD : 0 < D) (t u : ℕ) :
    t*X.coeff D true*u^D = X.plus D u t := by
  rw [X.coeff_left hD,plus,mul_pow];ring

theorem right_pos (D t u : ℕ) :
    t*X.coeff D false*u^D = X.minus D u t := by
  simp only [coeff,minus,Bool.false_eq_true,ite_false];ring

theorem product (hp : P ⊆ window Z) (D : ℕ) (s : Bool) :
    PrimeProduct (X.X ∪ X.Y) (X.coeff D s) := by
  have h : X.X ∪ X.Y ⊆ P := union_subset X.left X.right
  have hh : ∀ p ∈ X.X ∪ X.Y, Nat.Prime p := fun _ h' => (inWindow (hp (h h'))).1
  unfold coeff
  apply ((packet_product hh subset_union_left).power _).mul
  apply packet_product hh
  split
  · exact subset_union_left
  · exact subset_union_right

theorem upper (hp : P ⊆ window Z) (hD : 0 < D) (s : Bool) :
    (X.coeff D s:ℝ) ≤ ((2*Z)^k)^D := by
  have h : (packet X.X:ℝ) ≤ (2*Z)^k := (packet_upper (X.left.trans hp)).trans_eq
    (congrArg _ X.lsize)
  have h' : (packet (if s then X.X else X.Y):ℝ) ≤ (2*Z)^k := by
    split
    · exact h
    exact (packet_upper (X.right.trans hp)).trans_eq (congrArg _ X.rsize)
  rw [coeff,Nat.cast_mul,Nat.cast_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h _) h' (by positivity)
    (pow_nonneg ((Nat.cast_nonneg _).trans h) _)).trans_eq (by rw [← pow_succ,Nat.sub_add_cancel hD])

theorem together (X' : Match P M k) :
    (X'.X ∪ X'.Y).Nonempty := by
  by_contra he
  have hh := not_nonempty_iff_eq_empty.mp he
  exact X'.diff ((union_eq_empty.mp hh).1.trans (union_eq_empty.mp hh).2.symm)

end Match

end PowerClasses
