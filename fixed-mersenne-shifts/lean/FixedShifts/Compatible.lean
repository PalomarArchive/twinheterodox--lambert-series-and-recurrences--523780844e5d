module
public import FixedShifts.Sequence

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset

variable {k i j d x t W U : ℕ}

theorem width_le (k : ℕ) : width k ≤ size k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 5*k ≤ 8*k by omega)

/-- If an offset in a later block is divisible by a shifted index,
that index is small and its first copy is common to the whole block. -/
def Common (k i U d : ℕ) := d ≤ i+1 ∧ ∀ t ∈ Icc 1 (width k), t*(d-1) ∣ U

namespace Schedule

variable (F : Schedule)

theorem local_change (hi : F.start ≤ i) (hx : x < size (F.K i)) (hd : F.moved d)
    (h : cut (F.K i) i < d) (hm : d ∣ F.U i + x) : d ∈ F.list i := by
  obtain ⟨j,hj,hj'⟩ := hd
  rcases lt_trichotomy j i with hji|rfl|hij
  · have hv := changed_mark (F.block hj).positive hj'
    exact (F.avoid_past hj hji (mem_union_left _ (mem_union_left _ hv)) hx h hm).elim
  · exact hj'
  have hv := mark (F.block hi).positive hx hm
  obtain ⟨h',y,hy,hd',_⟩ := changed hj'
  exact (F.avoid_past hi hij (mem_union_left _ (mem_union_left _ hv))
    (mem_Ico.mp hy).2 h' hd').elim

theorem permanent (hi : F.start ≤ i) (hx : x < size (F.K i))
    (h : cut (F.K i) i < d) (hm : d ∣ F.U i + x)
    (ha : (F.U i + x)/d ≤ cut (F.K i) i) : ¬ F.moved d := by
  intro hd
  exact protect (F.ok i hi).szcut hx hm ha (F.local_change hi hx hd h hm)

theorem previous (hi : F.start ≤ i) (hx : x < size (F.K i))
    (_hj : F.start ≤ j) (hd : d ∈ F.list j) (he : d-1 ∣ F.U i + x) : j < i := by
  rcases lt_trichotomy j i with hji|rfl|hij
  · exact hji
  · obtain ⟨h,y,hy,hm,ha⟩ := changed hd
    exact ((F.safe hi).self y (mem_Ico.mp hy).2 x hx d h hm ha he).elim
  have hv := mark (F.block hi).positive hx he
  have h' := (changed hd).1
  have ht := cut_two (F.K j) j
  have hn : d ∈ bans (F.K i) (F.U i) :=
    mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨d-1,hv,by omega⟩))
  obtain ⟨y,hy,hm,_⟩ := (changed hd).2
  exact (F.avoid_past hi hij hn (mem_Ico.mp hy).2 h' hm).elim

theorem common (hi : F.start ≤ i) (hx : x < size (F.K i))
    (hd : F.moved d) (he : d-1 ∣ F.U i + x) : Common (F.K i) i (F.U i) d := by
  have h2 := (F.moved_large hd).2
  obtain ⟨j,hj,h⟩ := hd
  have hji := F.previous hi hx hj h he
  have hv := changed_mark (F.block hj).positive h
  have hl : d-1 ≤ cut (F.K i) i := le_of_not_gt fun ht =>
    F.avoid_past hj hji (mem_union_right _ (mem_image_of_mem (·-1) hv)) hx ht he
  have sm : (d-1).primeFactors ⊆ Icc 1 (2*size (F.K i)) := by
    intro p hp
    obtain ⟨pr,hp',_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨pr.pos,le_of_not_gt fun hg =>
      ((F.block hi).rough x hx _ pr (hp'.trans he) hg).not_ge
        ((Nat.le_of_dvd (by omega) hp').trans hl)⟩
  have hr : F.S.R j < 2*size (F.K i) := lt_of_not_ge fun e =>
    F.fresh hj h (sm.trans (Icc_subset_Icc le_rfl e))
  obtain ⟨y,hy,hm,_⟩ := (changed h).2
  have hu := F.block hj
  have hu' := (F.ok j hj).last hu (mem_Ico.mp hy).2
  have hdt := (Nat.le_of_dvd (Nat.add_pos_left hu.positive _) hm).trans
    (hu'.trans (Nat.pow_le_pow_right (by decide) (F.S.past _ _ hr)))
  have hsm : d-1 ∈ smooth (2*size (F.K i)) (F.S.b (F.K i)) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,sm⟩
  have mult (t : ℕ) (ht : t ∈ Icc 1 (width (F.K i))) :
      t*(d-1) ∣ F.S.W (F.K i) := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp ht
    exact supply_old ha (hb.trans ((width_le _).trans (by omega))) hsm
  have hw : 1 ∈ Icc 1 (width (F.K i)) := mem_Icc.mpr ⟨le_rfl,by unfold width; exact Nat.one_le_pow _ _ (by decide)⟩
  have h₁ := mult 1 hw
  rw [one_mul] at h₁
  have := (Nat.le_of_dvd (F.S.modulus _).pos h₁).trans (F.ok i hi).small
  exact ⟨by omega,fun t ht => (mult t ht).trans (F.block hi).mult⟩

end Schedule
end FixedShifts.Screen
