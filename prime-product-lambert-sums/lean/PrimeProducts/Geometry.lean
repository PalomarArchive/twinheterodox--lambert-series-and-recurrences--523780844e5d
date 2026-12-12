module

public import PrimeProducts.Dilations

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open PrimePowersLambert

def den (D a : ℕ) (t : Node) := a + D.factorial*t.1
def off (D : ℕ) (t : Node) := D.factorial*t.2.1
def digit (k : ℕ) (t : Node) := k*t.1-t.2.1
def shift (D a : ℕ) (t : Node) (k : ℕ) := k*a + D.factorial*digit k t

structure Frame (S : Finset Node) (K J D a : ℕ) : Prop where
  range : K < J
  size : J < D
  pos : 0 < a
  res : a ≡ 1 [MOD D.factorial]
  basic : bounded K S
  code : ∀ k, k ≤ J → (k=0 ∨ K < k) → uniqueDigits D k S

namespace Frame
variable {S : Finset Node} {K J D a : ℕ}

theorem first (h : Frame S K J D a) {t : Node} (ht : t ∈ S) : t.1 < D := by
  have hh := ((h.code 0 (by omega) (.inl rfl)).1 t ht).2
  simpa [projection] using hh

theorem den_pos (h : Frame S K J D a) (t : Node) : 0 < den D a t :=
  Nat.add_pos_left h.pos _

theorem den_rough (h : Frame S K J D a) (t : Node) : rough D (den D a t) := by
  intro p hp hd
  by_contra! hn
  have hv := (Nat.Prime.dvd_factorial hp).mpr hn
  exact hp.not_dvd_one ((((mod_step a D.factorial t.1).trans h.res).dvd_iff hv).mp hd)

theorem coprime (h : Frame S K J D a) :
    (S : Set Node).Pairwise (Function.onFun Nat.Coprime (den D a)) := by
  intro i hi j hj hn
  apply Nat.coprime_of_dvd'
  intro p hp h₁ h₂
  have he := mod_distinct h.res (h.first hi) (h.first hj) hp h₁ h₂
  exact (hn ((h.code 0 (by omega) (.inl rfl)).2 hi hj (by simp [projection,he]))).elim

theorem repr (h : Frame S K J D a) {t : Node} (ht : t ∈ S)
    {k : ℕ} (hk : K < k) : projection k t = (digit k t:ℤ) := by
  have hv := (h.basic t ht).1.trans (Nat.mul_le_mul_right t.1 hk.le)
  simp [projection,show k ≠ 0 by omega,digit,Int.natCast_sub hv]

theorem digit_lt (h : Frame S K J D a) {t : Node} (ht : t ∈ S)
    {k : ℕ} (hk : K < k) (hj : k ≤ J) : digit k t < D := by
  have he := ((h.code k hj (.inr hk)).1 t ht).2
  rw [h.repr ht hk] at he
  exact_mod_cast he

theorem shift_eq (h : Frame S K J D a) {t : Node} (ht : t ∈ S)
    {k : ℕ} (hk : K < k) : shift D a t k + off D t = k*den D a t := by
  have hv := (h.basic t ht).1.trans (Nat.mul_le_mul_right t.1 hk.le)
  rw [shift,off,add_assoc,← mul_add,digit,Nat.sub_add_cancel hv,den]
  ring

theorem shift_inj (h : Frame S K J D a) {i j : Node} (hi : i ∈ S) (hj : j ∈ S)
    {k l : ℕ} (hk : K < k) (hk' : k ≤ J) (hl : K < l) (hl' : l ≤ J)
    (he : shift D a i k = shift D a j l) : i = j ∧ k = l := by
  have hm (t : Node) (m : ℕ) : shift D a t m ≡ m [MOD D.factorial] := by
    apply (mod_step _ _ _).trans
    simpa using h.res.mul_left m
  have hd := h.size.trans_le (Nat.self_le_factorial D)
  have he' := ((hm i k).symm.trans (he.symm ▸ hm j l : shift D a i k ≡ l [MOD D.factorial])).eq_of_lt_of_lt
    (hk'.trans_lt hd) (hl'.trans_lt hd)
  subst l
  have hv := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos D) (Nat.add_left_cancel he)
  exact ⟨(h.code k hk' (.inr hk)).2 hi hj (by rw [h.repr hi hk,h.repr hj hk,hv]),rfl⟩

end Frame

end PrimeProducts
