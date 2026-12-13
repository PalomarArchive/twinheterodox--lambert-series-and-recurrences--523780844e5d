module

public import PrimePairs.Budget
public import PrimeClasses.Avoid

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {S : Finset ℕ} {A M : ℕ}

/-- Multiply only the required differences. The value of a digit may be
far larger than the number of distinct digits. -/
def gaps (f : ι → ℕ) := ∏ i, ∏ j, max 1 (f j - f i)

theorem gaps_pos (f : ι → ℕ) : 0 < gaps f := by
  apply prod_pos
  intro i _
  exact prod_pos fun j _ => lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)

theorem gaps_dvd (f : ι → ℕ) {i j : ι} (h : f i < f j) :
    f j - f i ∣ gaps f := by
  have hle : 1 ≤ f j - f i := by omega
  have hd := dvd_prod_of_mem (fun x => max 1 (f x - f i)) (mem_univ j)
  rw [max_eq_right hle] at hd
  exact hd.trans (dvd_prod_of_mem (fun y => ∏ x, max 1 (f x - f y)) (mem_univ i))

theorem separated_mod {p : ℕ} (hp : Nat.Prime p) (hc : p.Coprime A) {f : ι → ℕ}
    (hg : gaps f ∣ A) (i j : ι) (he : f i ≡ f j [MOD p]) : f i = f j := by
  have bound (u v) (h : f u ≡ f v [MOD p]) : f v ≤ f u := by
    by_contra! hl
    have hd := (Nat.modEq_iff_dvd' hl.le).mp h
    exact hp.ne_one (hc.eq_one_of_dvd (hd.trans ((gaps_dvd f hl).trans hg)))
  exact Nat.le_antisymm (bound _ _ he.symm) (bound _ _ he)

namespace ArrayData
variable {a : ArrayData ι}

def stride (a : ArrayData ι) (S : Finset ℕ) (M : ℕ) :=
  2 * M * gaps a.u * ∏ h ∈ S, h * gaps (a.proj h)

structure Ready (a : ArrayData ι) (S : Finset ℕ) (A : ℕ) : Prop where
  first : Function.Injective a.u
  positive : 0 < A
  sep : gaps a.u ∣ A
  small : ∀ h ∈ S, h < A
  factor : ∀ h ∈ S, h ∣ A
  projSep : ∀ h ∈ S, gaps (a.proj h) ∣ A

theorem ready (hu : Function.Injective a.u) (hs : ∀ h ∈ S, 0 < h) (hm : 0 < M) :
    Ready a S (a.stride S M) := by
  have hp : 0 < ∏ h ∈ S, h * gaps (a.proj h) :=
    prod_pos (fun h hh => Nat.mul_pos (hs h hh) (gaps_pos _))
  have hmain := gaps_pos a.u
  have hd (h) (hh : h ∈ S) := dvd_prod_of_mem (fun n => n*gaps (a.proj n)) hh
  unfold stride
  constructor
  · exact hu
  · positivity
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · intro h hh
    have he := Nat.le_of_dvd hp ((dvd_mul_right ..).trans (hd h hh))
    exact he.trans_lt (lt_mul_of_one_lt_left hp (by
      have := Nat.mul_le_mul (show 1 ≤ M from hm) (show 1 ≤ gaps a.u from hmain)
      rw [Nat.mul_assoc];omega))
  · exact fun h hh => dvd_mul_of_dvd_right ((dvd_mul_right ..).trans (hd h hh)) _
  · exact fun h hh => dvd_mul_of_dvd_right ((dvd_mul_left ..).trans (hd h hh)) _

theorem multiple (a : ArrayData ι) (S : Finset ℕ) (M : ℕ) : M ∣ a.stride S M :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _

omit [Fintype ι] in
theorem den_coprime (a : ArrayData ι) (A : ℕ) (i : ι) : (a.den A i).Coprime A :=
  (Nat.coprime_add_mul_left_left ..).mpr (Nat.coprime_one_left _)

namespace Ready

theorem pairwise (hr : Ready a S A) {i j : ι} (hne : i ≠ j) :
    (a.den A i).Coprime (a.den A j) := by
  apply Nat.coprime_of_dvd'
  intro p hp hi hj
  have hc := Nat.Coprime.of_dvd_left hi (a.den_coprime A i)
  have he := (Nat.modEq_zero_iff_dvd.mpr hi).trans (Nat.modEq_zero_iff_dvd.mpr hj).symm
  have h := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) he)
  exact (hne (hr.first (separated_mod hp hc hr.sep i j h))).elim

theorem unique (hr : Ready a S A) {h t : ℕ} (hh : h ∈ S) (ht : t ∈ S)
    (hu : Function.Injective (a.proj h)) {i j : ι}
    (he : a.shift A h i = a.shift A t j) : h = t ∧ i = j := by
  have hm := a.mod_step A h i
  rw [he] at hm
  have e := (hm.symm.trans (a.mod_step A t j)).eq_of_lt_of_lt (hr.small h hh) (hr.small t ht)
  subst t
  exact ⟨rfl,hu (Nat.eq_of_mul_eq_mul_left hr.positive (Nat.add_left_cancel he))⟩

end Ready
end ArrayData
end PrimePairs
