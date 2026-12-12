module

public import PrimeProducts.Loss
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

theorem mod_neg (a n : ℕ) (hn : 0 < n) : n ∣ (n-a%n)+a := by
  rw [← Nat.modEq_zero_iff_dvd]
  have h := (Nat.mod_modEq a n).symm.add_left (n-a%n)
  rw [Nat.sub_add_cancel (Nat.mod_lt a hn).le] at h
  exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem mod_step (x W j : ℕ) : x + W*j ≡ x [MOD W] := by
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right W j)).add_left x

theorem prime_in_prod {ι : Type} {S : Finset ι} {R : ι → ℕ} {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ i ∈ S, R i) : ∃ i ∈ S, p ∣ R i := by
  by_contra! hn
  exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr
    fun i hi => hp.coprime_iff_not_dvd.mpr (hn i hi))) h

theorem reserve {ι : Type} (S : Finset ι) (R u : ι → ℕ) (D : ℕ)
    (hr : ∀ i ∈ S, 0 < R i ∧ rough D (R i))
    (hc : (S : Set ι).Pairwise (Function.onFun Nat.Coprime R)) :
    let W := D.factorial * ∏ i ∈ S, R i
    ∃ x < W, x ≡ 1 [MOD D.factorial] ∧ ∀ i ∈ S, R i ∣ x + D.factorial*u i := by
  intro W
  have hW : 0 < W := Nat.mul_pos (Nat.factorial_pos _) (prod_pos fun i hi => (hr i hi).1)
  have ha : D.factorial.Coprime (∏ i ∈ S, R i) := by
    rw [Nat.coprime_prod_right_iff]
    intro i hi
    apply Nat.coprime_of_dvd'
    intro p hp hd he
    exact (((hr i hi).2 p hp he).not_ge ((Nat.Prime.dvd_factorial hp).mp hd)).elim
  obtain ⟨y,hy⟩ := Nat.chineseRemainderOfFinset
    (fun i => R i - (D.factorial*u i)%R i) R S (fun i hi => (hr i hi).1.ne') hc
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder ha 1 y
  have hm := Nat.mod_modEq z W
  refine ⟨z%W,Nat.mod_lt _ hW,(hm.of_dvd (dvd_mul_right ..)).trans hz,?_⟩
  intro i hi
  have hd := dvd_prod_of_mem R hi
  have he := ((hm.of_dvd (dvd_mul_left ..)).trans hz').of_dvd hd
  exact (((he.trans (hy i hi)).add_right _).dvd_iff (dvd_refl _)).mpr
    (mod_neg _ _ (hr i hi).1)

theorem mod_distinct {D a x y p : ℕ} (hm : a ≡ 1 [MOD D.factorial])
    (hx : x < D) (hy : y < D) (hp : p.Prime)
    (h : p ∣ a + D.factorial*x) (h' : p ∣ a + D.factorial*y) : x = y := by
  have hpd : ¬ p ∣ D.factorial := fun hd => hp.not_dvd_one
    ((((mod_step a D.factorial x).trans hm).dvd_iff hd).mp h)
  have hd : D < p := lt_of_not_ge (mt (Nat.Prime.dvd_factorial hp).mpr hpd)
  have he := (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr h').symm
  have hs := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hpd)
    (he.add_left_cancel' a)
  exact hs.eq_of_lt_of_lt (hx.trans hd) (hy.trans hd)

end PrimeProducts
