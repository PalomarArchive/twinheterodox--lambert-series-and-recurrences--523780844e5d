module

public import FormPrimes.Separate

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

open scoped NumberTheorySymbols

theorem first_power {p a n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ha : ¬ p ∣ a)
    (hd : p ∣ a^2 + n) :
    ∃ t : ℕ, p ∣ t^2 + n ∧ ¬ p^2 ∣ t^2 + n := by
  by_cases he : p^2 ∣ a^2 + n
  · refine ⟨a+p,?_,?_⟩
    · rw [show (a+p)^2 + n = (a^2+n) + p*(2*a+p) by ring]
      exact dvd_add hd (dvd_mul_right _ _)
    intro ht
    rw [show (a+p)^2 + n = (a^2+n+p^2) + p*(2*a) by ring] at ht
    have h := (Nat.dvd_add_iff_right (dvd_add he (dvd_refl _))).mpr ht
    rw [sq] at h
    exact ha ((hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos h)).resolve_left
      (Nat.not_dvd_of_pos_of_lt (by decide) hp2))
  exact ⟨a,hd,he⟩

theorem pick_root {p k M : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : ¬ p ∣ k) (hm : ¬ p ∣ M) (hs : J(-(k:ℤ) | p) = 1) :
    ∃ t : ℕ, p ∣ t^2 + k*M^2 ∧ ¬ p^2 ∣ t^2 + k*M^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one hs
  push_cast at hx
  let a := (x * M).val
  have hd : p ∣ a^2 + k*M^2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [show (a : ZMod p) = x * M from ZMod.natCast_zmod_val _,mul_pow,sq x,← hx]
    ring
  apply first_power hp hp2 _ hd
  intro ha
  have ht := (Nat.dvd_add_iff_right (dvd_pow ha (by decide : 2 ≠ 0))).mpr hd
  exact hm (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ht).resolve_left hk))

theorem exclude {p l w : ℕ} (hp : p.Prime) (hs : J(-(l:ℤ) | p) = -1)
    (hw : p ∣ w) (hw2 : ¬ p^2 ∣ w) : represented l w = false := by
  have : Fact p.Prime := ⟨hp⟩
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [represented,decide_eq_true_eq] at he
  obtain ⟨x,y,hxy⟩ := he
  have hd : (p:ℤ) ∣ x^2 - (-(l:ℤ))*y^2 := by
    rw [neg_mul,sub_neg_eq_add,hxy]
    exact_mod_cast hw
  obtain ⟨hx,hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one hs hd
  apply hw2
  have hd2 : (p:ℤ)^2 ∣ (w:ℤ) := by
    rw [← hxy]
    exact dvd_add (pow_dvd_pow_of_dvd hx _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy _) _)
  exact_mod_cast hd2

end FormPrimes
