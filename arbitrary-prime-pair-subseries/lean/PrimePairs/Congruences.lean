module

public import PrimePairs.Stride

@[expose] public section
noncomputable section
namespace PrimePairs.ArrayData
open Finset
open scoped Classical

variable {ι : Type} {a : ArrayData ι} {A n : ℕ} {m : ι → ℕ} {S : Finset ℕ}

structure Starts (a : ArrayData ι) (A n : ℕ) (m : ι → ℕ) : Prop where
  eq : ∀ i, a.den A i * m i = n + a.off A i
  dvd : ∀ i, a.den A i ∣ m i

theorem Starts.factor (hs : Starts a A n m) (i : ι) (h : ℕ) :
    a.den A i * (m i+h) = n + a.shift A h i := by
  rw [mul_add,hs.eq,a.affine,mul_comm h,add_assoc,add_comm (a.off A i)]

theorem Starts.residue (hs : Starts a A n m) (i : ι) : m i ≡ n [MOD A] := by
  have he : a.den A i ≡ 1 [MOD A] := by simp [den,Nat.ModEq,Nat.add_mul_mod_self_left]
  have hx := (he.mul_right (m i)).symm
  rw [one_mul,hs.eq] at hx
  exact hx.trans (PrimeProducts.mod_step ..)

variable [Fintype ι]

def modulus (a : ArrayData ι) (A : ℕ) := ∏ i, (a.den A i)^2

theorem mod_pos (a : ArrayData ι) (A : ℕ) : 0 < a.modulus A :=
  prod_pos (fun i _ => pow_pos (a.pos A i) _)

theorem den_dvd (a : ArrayData ι) (A : ℕ) (i : ι) : a.den A i ∣ a.modulus A :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_prod_of_mem _ (mem_univ i))

theorem clean (a : ArrayData ι) (A : ℕ) : (a.modulus A).Coprime A :=
  Nat.coprime_prod_left_iff.mpr fun i _ => (a.den_coprime A i).pow_left 2

theorem lift (hr : Ready a S A) : ∃ y, ∀ n, n ≡ y [MOD a.modulus A] →
    ∃ m, Starts a A n m := by
  let D := fun i => a.den A i ^2
  let b := fun i => D i - a.off A i % D i
  have hp (i) : 0 < D i := pow_pos (a.pos A i) _
  obtain ⟨y,hy⟩ := Nat.chineseRemainderOfFinset b D univ
    (fun i _ => (hp i).ne') (fun i _ j _ h => ((hr.pairwise h).pow_left _).pow_right _)
  refine ⟨y,?_⟩
  intro n hn
  have hd (i) : D i ∣ n + a.off A i := by
    have hx := (hn.of_dvd (show D i ∣ a.modulus A from dvd_prod_of_mem D (mem_univ i))).trans
      (hy i (mem_univ _))
    exact ((hx.add_right (a.off A i)).dvd_iff (dvd_refl _)).mpr (PrimeProducts.mod_neg _ _ (hp i))
  choose x hx using hd
  refine ⟨fun i => a.den A i * x i,⟨fun i => ?_, fun i => dvd_mul_right _ _⟩⟩
  rw [hx]
  dsimp only [D]
  rw [sq,mul_assoc]

theorem Starts.own (hs : Starts a A n m) (hr : Ready a S A) (i : ι) {h : ℕ} (hh : h ∈ S) :
    (a.den A i).Coprime (m i+h) := by
  apply Nat.coprime_of_dvd'
  intro p _ hp hx
  have hd := (Nat.dvd_add_iff_right (hp.trans (hs.dvd i))).mpr hx
  exact dvd_of_eq ((Nat.Coprime.of_dvd_left hp (a.den_coprime A i)).eq_one_of_dvd
    (hd.trans (hr.factor _ hh)))

theorem Starts.avoid (hs : Starts a A n m) (hr : Ready a S A) (i : ι)
    {h : ℕ} (hh : h ∈ S) (hu : Function.Injective (a.proj h)) :
    (a.modulus A).Coprime (m i+h) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  apply Nat.Coprime.pow_left
  by_cases hij : i = j
  · subst j
    exact hs.own hr i hh
  apply Nat.coprime_of_dvd'
  intro p hp hj hx
  have h₁ : p ∣ n + a.shift A h i := by
    rw [← hs.factor]
    exact dvd_mul_of_dvd_right hx _
  have h₂ : p ∣ n + a.shift A h j := by
    rw [← hs.factor]
    exact dvd_mul_of_dvd_left hj _
  have he := (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  have hc := Nat.Coprime.of_dvd_left hj (a.den_coprime A j)
  have ht := Nat.ModEq.add_left_cancel (Nat.ModEq.refl n) he
  have ha := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel (Nat.ModEq.refl h) ht)
  exact (hij (hu (separated_mod hp hc (hr.projSep h hh) i j ha))).elim

end PrimePairs.ArrayData
