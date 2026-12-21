module

public import FormPrimes.Power.Lift

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Lines
open scoped Classical

variable {p n D A m j i e B J H z v w y N : ℕ}

def location (z v m j i e : ℕ) : ℤ :=
  (v:ℤ)^e*((z:ℤ)+j-m)+i-j

theorem location_eq (A u v D m j i e : ℕ) :
    location (A*u^D) v m j i e = signal A u v D m j i e := by
  simp [location,signal]

theorem location_mod (m j i e : ℕ) (hz : z ≡ w [MOD N]) (hv : v ≡ y [MOD N]) :
    location z v m j i e ≡ location w y m j i e [ZMOD N] := by
  have h := ((Int.natCast_modEq_iff.mpr hz).add (Int.ModEq.refl j)).sub (Int.ModEq.refl m)
  exact ((((Int.natCast_modEq_iff.mpr hv).pow e).mul h).add (Int.ModEq.refl i)).sub
    (Int.ModEq.refl j)

structure Stamp (p n z v m j i e J H B : ℕ) : Prop where
  hit : (p:ℤ)^(n-1) ≡ location z v m j i e [ZMOD ↑(p^n:ℕ)]
  clear : ∀ j' i' e', j' ≤ J → i' ≤ H → e' ≤ B → (e' ≠ e ∨ j' ≠ j ∨ i' ≠ i) →
    ¬(p:ℤ) ∣ location z v m j' i' e'

theorem Stamp.move (s : Stamp p n z v m j i e J H B) (hn : 0 < n)
    (hz : z ≡ w [MOD p^n]) (hv : v ≡ y [MOD p^n]) : Stamp p n w y m j i e J H B := by
  refine ⟨s.hit.trans (location_mod m j i e hz hv),fun j' i' e' hj hi he hd => ?_⟩
  have hp := dvd_pow_self p hn.ne'
  exact fun h => s.clear _ _ _ hj hi he hd
    ((location_mod m j' i' e' (hz.of_dvd hp) (hv.of_dvd hp)).dvd_iff.mpr h)

theorem Stamp.exact_at (s : Stamp p n z v m j i e J H B) (hp : p.Prime)
    (hn : 0 < n) (h : (N:ℤ) = location z v m j i e) : Exact N p n := by
  have hu : p^(n-1) ≡ N [MOD p^n] := Int.natCast_modEq_iff.mp (by rw [h,Nat.cast_pow];exact s.hit)
  exact ⟨(hu.dvd_iff (pow_dvd_pow _ (by omega : n-1 ≤ n))).mp (dvd_refl _),
    fun hd => (show ¬n ≤ n-1 by omega)
      ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((hu.dvd_iff (dvd_refl _)).mpr hd))⟩

theorem stamp_exists (hp : p.Prime) (ha : ¬p ∣ A) (hD : 0 < D) (hDp : D < p)
    (hJ : J < p) (hH : H < p) (hj : j ≤ J) (hm : m ≤ J) (hi : i ≤ H)
    (hne : i ≠ j) (hd : j ≠ m) (he : 0 < e) (hb : e ≤ B)
    (hl : expense D J B H < p) (hn : 2 ≤ n) :
    ∃ u v : ℕ, ¬p ∣ u ∧ ¬p ∣ v ∧ Stamp p n (A*u^D) v m j i e J H B := by
  let _ := Fact.mk hp
  have ha' : (A:ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff ..).mp h)
  have hD' : (D:ZMod p) ≠ 0 := fun h =>
    hDp.not_ge (Nat.le_of_dvd hD ((ZMod.natCast_eq_zero_iff ..).mp h))
  obtain ⟨u,v,hu,hv,hz,hx⟩ := local_choice ha' hD hJ hH hj hm hi hne hd he hb hl
  obtain ⟨U,hU,ht⟩ := target ha' hD' hu hv hz hn
  refine ⟨U,v.val,?_,?_,⟨by rw [location_eq,Nat.cast_pow]; exact ht,?_⟩⟩
  · rw [← ZMod.natCast_eq_zero_iff,hU]
    exact hu
  · rw [← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
    exact hv
  intro j' i' e' hj' hi' he' hd'
  rw [location_eq,← ZMod.intCast_zmod_eq_zero_iff_dvd,residue,hU,ZMod.natCast_zmod_val]
  exact hx _ _ _ hj' hi' he' hd'

end PowerClasses
