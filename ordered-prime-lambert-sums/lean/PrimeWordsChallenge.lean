module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PrimeWords
open Finset

/-- Equal-projection fibers cancel precisely when their signed sums against all
integer-valued tests vanish. A singleton indicator isolates any chosen fiber. -/
def rows (H L : ℤ) (n : ℕ) (P : ℤ → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u v s : ι → ℤ),
    Fintype.card ι = n ∧ Function.Injective u ∧
    (∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ v i ≤ L*u i ∧ (s i = 1 ∨ s i = -1)) ∧
    (∃ i, u i = 0 ∧ v i = 0 ∧ s i = 1) ∧
    (∀ k, P k → ∀ f : ℤ → ℤ, (∑ i, s i * f (k*u i - v i)) = 0) ∧
    (∀ k, L < k → k ≤ H → Function.Injective (fun i => k*u i - v i))

def x (i : Fin 6) : ℤ := if i.val ≤ 2 then i.val else (i.val:ℤ)+1
def y (i : Fin 6) : ℤ := match i with
  | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 10 | 4 => 8 | 5 => 12
def sign (i : Fin 6) : ℤ := if i.val = 0 ∨ i.val = 3 ∨ i.val = 4 then 1 else -1

theorem combine {H A L : ℤ} (ha : A ≤ L) {m n : ℕ} {P Q R : ℤ → Prop}
    (p : rows H A m P) (q : rows H L n Q) (r : ∀ k, R k → P k ∨ Q k) :
    rows H L (m*n) R := by
  sorry

theorem six (H t : ℤ) (ht : 0 ≤ t) :
    rows H (t+4) 6 (fun k => k-t=1 ∨ k-t=2 ∨ k-t=4) := by
  sorry

theorem twelve (H t : ℤ) (ht : 0 ≤ t) :
    rows H (t+4) 12 (fun k => t < k ∧ k ≤ t+4) := by
  sorry

theorem compressed (g : ℕ) (H : ℤ) :
    rows H (4*g) (12^g) (fun k => 1 ≤ k ∧ k ≤ 4*g) := by
  sorry

theorem isolate (d t : ℕ) (E : Finset (Fin d → ℕ)) (w : (Fin d → ℕ) → ℤ)
    (all : (fun _ => 1) ∈ E) (deg : ∀ e ∈ E, ∑ i, e i ≤ d) :
    (∑ I ∈ (univ : Finset (Fin d)).powerset, (-1:ℤ)^I.card *
      ∑ e ∈ E, w e * ∏ i, (Nat.choose (if i ∈ I then 0 else t) (e i) : ℤ)) =
    w (fun _ => 1)*(t:ℤ)^d := by
  sorry

end PrimeWords
