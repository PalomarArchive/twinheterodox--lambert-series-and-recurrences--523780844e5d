module
public import FixedShifts.Compatible

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset
variable {S : Setting} {k i U t y j d a : ℕ}

theorem multiple_test (B : Block k i (S.W k) U) (ht : t ∈ Icc 1 (width k))
    (ha : a ∈ Icc 1 (2*size k)) : t*a ∣ U :=
  (supply_pair (mem_Icc.mp ht).1 ((mem_Icc.mp ht).2.trans
    ((width_le k).trans (by omega))) (mem_Icc.mp ha).1 (mem_Icc.mp ha).2).trans B.mult

theorem short_factor (B : Block k i (S.W k) U) (ht : t ∈ Icc 1 (width k))
    (hy : U = t*y) (hj : j ∈ Icc 1 (depth k)) (hd : d ∣ y+j)
    (hsmall : d ≤ cut k i) : d ∣ j := by
  have ht' : 0 < t := (mem_Icc.mp ht).1
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have hx := small_index (mem_Icc.mp ht).2 (mem_Icc.mp hj).2
  have jl := (Nat.le_mul_of_pos_left j ht').trans hx.le
  have hjy : j ∣ y := by
    have h := multiple_test B ht (mem_Icc.mpr ⟨hj',by omega⟩ : j ∈ Icc 1 (2*size k))
    rw [hy] at h
    exact Nat.dvd_of_mul_dvd_mul_left ht' h
  have hv := Nat.mul_div_cancel' hjy
  have hw : y+j = j*(y/j+1) := by rw [mul_add,hv,mul_one]
  rw [hw] at hd
  refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_of_dvd fun p hp hpd hpw => ?_) hd
  have hpu : p ∣ U+t*j := by
    rw [hy,← mul_add,hw]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpw _) _
  have hpl : p ≤ 2*size k := le_of_not_gt fun hh =>
    (B.rough _ hx p hp hpu hh).not_ge ((Nat.le_of_dvd (Nat.pos_of_dvd_of_pos
      (by rwa [← hw] at hd) (by omega : 0 < y+j)) hpd).trans hsmall)
  have hm : (t*j)*p ∣ U := (supply_pair (Nat.mul_pos ht' hj') (by omega) hp.pos hpl).trans B.mult
  have hu : U = (t*j)*(y/j) := by rw [mul_assoc,hv,hy]
  rw [hu] at hm
  have hq := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos ht' hj') hm
  exact hp.not_dvd_one ((Nat.dvd_add_right hq).mp hpw)

theorem offset (hy : U = t*y) (hd : d ∣ y+j) :
    d ∣ U+t*j ∧ (U+t*j)/d = t*((y+j)/d) := by
  rw [hy,← mul_add]
  exact ⟨dvd_mul_of_dvd_right hd _,Nat.mul_div_assoc _ hd⟩

theorem long_quotient (ok : S.Ready k i) (B : Block k i (S.W k) U)
    (ht : t ∈ Icc 1 (width k)) (hy : U = t*y) (hj : j ∈ Icc 1 (depth k))
    (hd : d ∣ y+j) (ha : (y+j)/d ≤ j) :
    cut k i < d ∧ (U+t*j)/d ≤ cut k i := by
  have h₁ := small_index (mem_Icc.mp ht).2 (mem_Icc.mp hj).2
  have hu := ((offset hy hd).2.le.trans (Nat.mul_le_mul_left t ha)).trans
    (h₁.le.trans ok.szcut)
  refine ⟨lt_of_not_ge (fun h => ?_),hu⟩
  have he := Nat.div_mul_cancel (offset hy hd).1
  have hq := cut_le ok.level.1
  have hl := Nat.mul_le_mul (hu.trans hq) (h.trans hq)
  rw [he,← sq] at hl
  have hm := Nat.pow_le_pow_right (show 0 < radius k i by unfold radius; positivity)
    (show 2 ≤ 4 by decide)
  have := hm.trans B.low
  have := Nat.mul_pos (show 0 < t from (mem_Icc.mp ht).1) (show 0 < j from (mem_Icc.mp hj).1)
  omega

theorem Schedule.split {F : Schedule} (hi : F.start ≤ i)
    (ht : t ∈ Icc 1 (width (F.K i))) (hy : F.U i = t*y)
    (hj : j ∈ Icc 1 (depth (F.K i))) (hd : d ∣ y+j) (hm : ¬F.moved d) :
    d ∣ j ∨ (y+j)/d ∣ j := by
  have B := F.block hi
  by_cases h : d ≤ cut (F.K i) i
  · exact Or.inl (short_factor B ht hy hj hd h)
  right
  have h₁ := small_index (mem_Icc.mp ht).2 (mem_Icc.mp hj).2
  have ht' : 0 < t := (mem_Icc.mp ht).1
  have hj' : 0 < j := (mem_Icc.mp hj).1
  refine short_factor B ht hy hj (Nat.div_dvd_of_dvd hd) (le_of_not_gt fun hv => ?_)
  apply hm
  refine ⟨i,hi,change B.positive (mem_Ico.mpr ⟨Nat.mul_pos ht' hj',h₁⟩)
    (offset hy hd).1 (lt_of_not_ge h) ?_⟩
  rw [(offset hy hd).2]
  exact hv.trans_le (Nat.le_mul_of_pos_left _ ht')

end FixedShifts.Screen
