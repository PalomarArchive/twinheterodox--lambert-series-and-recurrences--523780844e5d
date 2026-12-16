module

public import LambertDigits.Counts
public import LambertDigits.Wheel

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

def period (P : Finset ℕ) := ∏ p ∈ P, p^2

def offset (P : Finset ℕ) (n : ℕ) := ∑ p ∈ P, shift (p^2) (n%(p^2))

def draw (P : Finset ℕ) (f : ℕ → ℕ) := spread (period P) (offset P) f

variable {P Q : Finset ℕ}

def valid (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p

theorem valid.pos (h : valid P) : 0 < period P :=
  prod_pos fun i hi => pow_pos (h i hi).pos _

theorem valid.coprime (h : valid P) (h' : valid Q) (he : Disjoint P Q) :
    Nat.Coprime (period P) (period Q) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  exact ((Nat.coprime_primes (h p hp) (h' q hq)).mpr
    (by rintro rfl;exact disjoint_left.mp he hp hq)).pow _ _

theorem offset_mod {n m : ℕ} (he : n ≡ m [MOD period P]) : offset P n = offset P m := by
  apply sum_congr rfl
  intro p hp
  exact congrArg (shift (p^2)) (he.of_dvd (dvd_prod_of_mem (fun i => i^2) hp))

theorem crt_sum (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (f : ℕ → ℕ → ℕ) :
    ∑ i ∈ range (a*b), f (i%a) (i%b) = ∑ i ∈ range a, ∑ j ∈ range b, f i j := by
  rw [← sum_product' (range a) (range b) f]
  refine sum_bij (fun i _ => (i%a,i%b)) (fun i _ =>
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt i ha),mem_range.mpr (Nat.mod_lt i hb)⟩)
    ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    have hm : i ≡ j [MOD a*b] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    exact hm.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    let x := Nat.chineseRemainder hc i j
    refine ⟨x.val,mem_range.mpr (Nat.chineseRemainder_lt_mul hc i j ha.ne' hb.ne'),?_⟩
    exact Prod.ext (Eq.trans x.property.1 (Nat.mod_eq_of_lt (mem_range.mp hi)))
      (Eq.trans x.property.2 (Nat.mod_eq_of_lt (mem_range.mp hj)))

theorem draw_split (h : valid P) (h' : valid Q) (he : Disjoint P Q)
    (f : ℕ → ℕ) : draw (P ∪ Q) f = draw P (draw Q f) := by
  funext x
  have hm : period (P ∪ Q) = period P * period Q := prod_union he
  rw [draw,spread,hm]
  refine Eq.trans ?_ (crt_sum _ _ h.pos h'.pos (h.coprime h' he)
    (fun i j => f (x+offset P i+offset Q j)))
  apply sum_congr rfl
  intro i _
  have hu : offset (P ∪ Q) i = offset P i + offset Q i := sum_union he
  rw [hu,← add_assoc,offset_mod (P:=P) (n:=i%period P) (m:=i) (Nat.mod_mod _ _),
    offset_mod (P:=Q) (n:=i%period Q) (m:=i) (Nat.mod_mod _ _)]

theorem draw_one (p : ℕ) (f : ℕ → ℕ) :
    draw {p} f = spread (p^2) (shift (p^2)) f := by
  funext x
  simp only [draw,period,prod_singleton,spread,offset,sum_singleton]
  exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (mem_range.mp hi)]

end Digits
end LambertDigits
