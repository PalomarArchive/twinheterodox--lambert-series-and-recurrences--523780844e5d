module

public import FormPrimes.Power.SiftedAverage

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

/-- Each shifted reading, as a function of the primary multiplier. -/
structure RowPoly (D : ℕ) where
  lead : ℕ
  constant : ℤ
  pos : 0 < lead

namespace RowPoly
variable {D n d m : ℕ} (Y : RowPoly D)

def value (n : ℕ) := (Y.lead:ℤ)*n^D+Y.constant
def content := Y.lead.gcd Y.constant.natAbs
def trimmed (n : ℕ) := (Y.value n).natAbs / Y.content

theorem content_pos : 0 < Y.content := Nat.gcd_pos_of_pos_left _ Y.pos
theorem content_dvd : Y.content ∣ Y.lead := Nat.gcd_dvd_left ..

theorem invariant (n : ℕ) : Y.lead.gcd (Y.value n).natAbs = Y.content := by
  have hh (a : ℕ) (h : a ∣ Y.lead) : a ∣ (Y.value n).natAbs ↔ a ∣ Y.constant.natAbs := by
    rw [← Int.natCast_dvd,← Int.natCast_dvd,value]
    exact dvd_add_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) _)
  exact Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    ((hh _ (Nat.gcd_dvd_left ..)).mp (Nat.gcd_dvd_right ..)))
    (Nat.dvd_gcd Y.content_dvd ((hh _ Y.content_dvd).mpr (Nat.gcd_dvd_right ..)))

theorem divides (n : ℕ) : Y.content ∣ (Y.value n).natAbs :=
  (Y.invariant n).symm.dvd.trans (Nat.gcd_dvd_right ..)

theorem factor (n : ℕ) : Y.content * Y.trimmed n = (Y.value n).natAbs :=
  Nat.mul_div_cancel' (Y.divides n)

theorem trim_dvd (n : ℕ) : Y.trimmed n ∣ (Y.value n).natAbs :=
  (dvd_mul_left ..).trans (Y.factor n).dvd

theorem trim_pos (h : Y.value n ≠ 0) : 0 < Y.trimmed n :=
  Nat.pos_of_dvd_of_pos (Y.trim_dvd n) (Int.natAbs_pos.mpr h)

theorem cast_dvd (h : d ∣ Y.trimmed n) : ((Y.content*d:ℕ):ℤ) ∣ Y.value n :=
  Int.natCast_dvd.mpr ((Nat.dvd_div_iff_mul_dvd (Y.divides n)).mp h)

theorem prime_to (hn : d ∣ Y.trimmed n) : d.Coprime (Y.lead / Y.content) := by
  apply Nat.Coprime.of_dvd_left hn
  unfold trimmed
  rw [← Y.invariant n]
  exact (Nat.coprime_div_gcd_div_gcd ((Y.invariant n).symm ▸ Y.content_pos)).symm

theorem same_power (hn : d ∣ Y.trimmed n) (hm : d ∣ Y.trimmed m) :
    n^D ≡ m^D [MOD d] := by
  apply Nat.ModEq.cancel_left_of_coprime (Y.prime_to hn)
  apply Nat.ModEq.mul_left_cancel' Y.content_pos.ne'
  rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' Y.content_dvd,Nat.modEq_iff_dvd]
  have hh := dvd_sub (Y.cast_dvd hm) (Y.cast_dvd hn)
  simpa only [value,add_sub_add_right_eq_sub,Nat.cast_mul,Nat.cast_pow] using hh

theorem target (d : ℕ) : ∃ a : ZMod d, ∀ n : ℕ, d ∣ Y.trimmed n → (n:ZMod d)^D = a := by
  by_cases h : ∃ m, d ∣ Y.trimmed m
  · obtain ⟨m,hm⟩ := h
    exact ⟨(m:ZMod d)^D,fun n hn => by
      simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (Y.same_power hn hm)⟩
  exact ⟨0,fun n hn => False.elim (h ⟨n,hn⟩)⟩

theorem unit_value (hD : 0 < D) (h : n.Coprime Y.constant.natAbs) :
    n.Coprime (Y.value n).natAbs := by
  apply Nat.coprime_of_dvd
  intro p pp hp hd
  have hd' := Int.natCast_dvd.mpr hd
  have hx : (p:ℤ) ∣ (Y.lead:ℤ)*n^D := dvd_mul_of_dvd_right
    (dvd_pow (Int.natCast_dvd_natCast.mpr hp) hD.ne') _
  exact pp.not_dvd_one (h ▸ Nat.dvd_gcd hp (Int.natCast_dvd.mp ((dvd_add_right hx).mp hd')))

end RowPoly

end PowerClasses
