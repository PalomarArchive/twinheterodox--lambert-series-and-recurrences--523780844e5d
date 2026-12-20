module
public import FixedShifts.Trial

@[expose] public section
noncomputable section
namespace FixedShifts.Screen.Trial
open Finset
open scoped Classical
variable {x : ℝ} (R : Trial x) {y j a : ℕ}

theorem ordinary (hy : R.Test y) (hj : j ∈ Icc 1 (depth R.k))
    (ha : a ∣ j) (h : y/a+j/a ∈ R.A) : (y+j)/a ∈ R.direct y j := by
  obtain ⟨t,ht,hu⟩ := hy.2
  have hm := ha.trans (R.small_mult hy hj)
  have hv := dvd_add hm ha
  have hd := Nat.div_dvd_of_dvd hv
  have he := Nat.div_div_self hv (by have := hy.pos; omega)
  have hl := Nat.le_of_dvd (show 0 < j from (mem_Icc.mp hj).1) ha
  have hw := long_quotient (R.F.ok R.i R.start) (R.F.block R.start) ht hu hj hd (he.le.trans hl)
  have hp := R.F.permanent R.start (small_index (mem_Icc.mp ht).2 (mem_Icc.mp hj).2)
    hw.1 (offset hu hd).1 hw.2
  rw [← Nat.add_div_of_dvd_left ha] at h
  refine mem_filter.mpr ⟨h,?_,hd⟩
  exact le_antisymm (Nat.le_of_not_gt fun hg => hp (R.change _ h
    (le_antisymm (shift_le _ _) hg))) (Nat.zero_le _)

theorem exact_count (hy : R.Test y) (hj : j ∈ Icc 1 (depth R.k)) (hm : j ≤ R.m) :
    R.corrected y j = #(j.divisors.filter fun a => y/a+j/a ∈ R.A) := by
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have hpos : y+j ≠ 0 := by omega
  have he : R.corrected y j = #(R.direct y j) := by
    unfold corrected
    split
    · rw [add_zero]
    rename_i h
    have hem : R.bent y j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hl := Nat.le_of_dvd (show 0 < j-1 by omega) (R.bend_short hy hj hd).2
      have hh := (R.app.limits d (mem_filter.mp hd).1).1
      omega
    rw [hem,card_empty,add_zero]
  rw [he]
  refine card_bij' (fun d _ => (y+j)/d) (fun a _ => (y+j)/a) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨h,_,hv⟩ := mem_filter.mp hd
    have hl := (R.app.limits d h).1
    have ha := (R.direct_short hy hj hd).resolve_left (fun h => by
      have := Nat.le_of_dvd hj' h; omega)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hj'.ne'⟩,by
      rw [← Nat.add_div_of_dvd_left ha,Nat.div_div_self hv hpos]; exact h⟩
  · intro a ha
    exact R.ordinary hy hj (Nat.dvd_of_mem_divisors (mem_filter.mp ha).1) (mem_filter.mp ha).2
  · exact fun d hd => Nat.div_div_self (mem_filter.mp hd).2.2 hpos
  · intro a ha
    have hv := Nat.dvd_of_mem_divisors (mem_filter.mp ha).1
    exact Nat.div_div_self (dvd_add (hv.trans (R.small_mult hy hj)) hv) hpos

theorem short_count (hy : R.Test y) (hj : j ∈ Icc 1 (depth R.k)) :
    R.corrected y j ≤ 3*j := by
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have hd : #(R.direct y j) ≤ 2*j := by
    have hb : R.direct y j ⊆ Icc 1 j ∪ (Icc 1 j).image (fun a => (y+j)/a) := by
      intro d hd
      have hv := (mem_filter.mp hd).2.2
      have hpos : 0 < y+j := by omega
      rcases R.direct_short hy hj hd with h|h
      · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h hj',Nat.le_of_dvd hj' h⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨_,mem_Icc.mpr
          ⟨Nat.pos_of_dvd_of_pos h hj',Nat.le_of_dvd hj' h⟩,Nat.div_div_self hv hpos.ne'⟩)
    refine (card_le_card hb).trans ((card_union_le _ _).trans
      ((Nat.add_le_add_left card_image_le _).trans ?_))
    rw [Nat.card_Icc]
    omega
  unfold corrected
  split
  · omega
  rename_i h
  have hb : R.bent y j ⊆ Icc 1 j := by
    intro d hh
    have hl := Nat.le_of_dvd (show 0 < j-1 by omega) (R.bend_short hy hj hh).2
    have := R.sz (mem_filter.mp hh).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hc := card_le_card hb
  rw [Nat.card_Icc] at hc
  omega

theorem long_count (hy : R.Test y) (hj : depth R.k < j) :
    R.corrected y j ≤ 2*2^(j/2) := by
  obtain ⟨t,ht,hu⟩ := hy.2
  have hp : 0 < R.u := (R.F.block R.start).positive
  have hv : R.direct y j ⊆ (R.u+t*j).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(offset hu (mem_filter.mp hd).2.2).1,by omega⟩
  have hb : R.bent y j ⊆ (R.u+t*(j-1)).divisors.image (·+1) := by
    intro d hd
    have := R.sz (mem_filter.mp hd).1
    have he := (mem_filter.mp hd).2.2
    rw [show y+j-1=y+(j-1) by omega] at he
    exact mem_image.mpr ⟨d-1,Nat.mem_divisors.mpr ⟨(offset hu he).1,by omega⟩,by omega⟩
  have tail := (R.F.block R.start).tail t ht
  have hd : #(R.direct y j) ≤ 2^(j/2) := (card_le_card hv).trans (tail _ hj.le)
  have he : #(R.bent y j) ≤ 2^(j/2) := (card_le_card hb).trans (card_image_le.trans
    ((tail (j-1) (show depth R.k ≤ j-1 by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  unfold corrected
  split <;> omega

end FixedShifts.Screen.Trial
