module
public import FixedShifts.Copies
public import FixedShifts.Schedules

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset
open scoped Classical

structure Trial (x : ℝ) where
  F : Schedule
  i : ℕ
  m : ℕ
  n : ℕ
  E : ℕ → Bool
  A : Finset ℕ
  start : F.start ≤ i
  lo : 2^(4*i) ≤ n
  hi : n < 2^(4*(i+1))
  init : 2 ≤ m
  app : Near E (x / 2^m) m n A
  change : ∀ d ∈ A, shift E d = 1 → F.moved d
  plain : ∀ d ∈ A, shift E d = 0 → ¬F.moved d ∨
    ∀ y < 2*n, ∀ j ≤ depth (F.K i), (y+j)/d ≤ cut (F.K i) i

namespace Trial
variable {x : ℝ} (R : Trial x) {t y d j : ℕ}

abbrev k := R.F.K R.i
abbrev u := R.F.U R.i

theorem kl : 2000 ≤ R.k := R.F.large R.i R.start
theorem early : R.i + 1 < R.n := by
  have h := R.F.ok R.i R.start
  have := h.large
  exact (Nat.lt_two_pow_self (n:=R.i+1)).trans_le
    ((Nat.pow_le_pow_right (by decide) (by omega : R.i+1 ≤ 4*R.i)).trans R.lo)
theorem sz (hd : d ∈ R.A) : 3 ≤ d := by have := (R.app.limits d hd).1; have := R.init; omega

def Test (y : ℕ) := y < 2*R.n ∧ ∃ t ∈ Icc 1 (width R.k), R.u = t*y

theorem Test.pos {R : Trial x} (h : R.Test y) : 0 < y := by
  obtain ⟨_,t,_,ht⟩ := h
  have hp : 0 < R.u := (R.F.block R.start).positive
  rw [ht] at hp
  exact Nat.pos_of_mul_pos_left hp

def shared := R.A.filter fun d => shift R.E d = 1 ∧ Common R.k R.i R.u d
def direct (y j : ℕ) := R.A.filter fun d => shift R.E d = 0 ∧ d ∣ y+j
def bent (y j : ℕ) := R.A.filter fun d => shift R.E d = 1 ∧ d-1 ∣ y+j-1
def corrected (y j : ℕ) := #(R.direct y j) + if j=1 then 0 else #(R.bent y j)

theorem separate (hy : R.Test y) (hj : 0 < j) :
    #(FixedShifts.hits R.E R.A (y+j)) = #(R.direct y j) + #(R.bent y j) := by
  have h : FixedShifts.hits R.E R.A (y+j) = R.direct y j ∪ R.bent y j := by
    ext d
    simp only [FixedShifts.mem_hits,FixedShifts.hit,direct,bent,mem_union,mem_filter]
    have := hy.pos
    rcases Nat.eq_zero_or_pos (shift R.E d) with h|h
    · simp [h,show 0 < y+j by omega]
    · simp [le_antisymm (shift_le R.E d) h,show 1 < y+j by omega]
  rw [h,card_union_of_disjoint]
  exact disjoint_left.mpr fun a ha hb => by
    have := (mem_filter.mp ha).2.1
    have := (mem_filter.mp hb).2.1
    omega

theorem common_dvd (hy : R.Test y) (h : Common R.k R.i R.u d) : d-1 ∣ y := by
  obtain ⟨_,t,ht,hu⟩ := hy
  have he := h.2 t ht
  rw [hu] at he
  exact Nat.dvd_of_mul_dvd_mul_left (mem_Icc.mp ht).1 he

theorem bend_short (hy : R.Test y) (hj : j ∈ Icc 1 (depth R.k))
    (hd : d ∈ R.bent y j) : d ∈ R.shared ∧ d-1 ∣ j-1 := by
  obtain ⟨ha,hs,he⟩ := mem_filter.mp hd
  have hp := (mem_Icc.mp hj).1
  rw [show y+j-1=y+(j-1) by omega] at he
  obtain ⟨t,ht,hu⟩ := hy.2
  have hx := small_index (mem_Icc.mp ht).2
    ((Nat.sub_le j 1).trans (mem_Icc.mp hj).2)
  have hv : d-1 ∣ R.u + t*(j-1) := by
    rw [hu,← mul_add]
    exact dvd_mul_of_dvd_right he _
  have hc := R.F.common R.start hx (R.change d ha hs) hv
  exact ⟨mem_filter.mpr ⟨ha,hs,hc⟩,(Nat.dvd_add_right (R.common_dvd hy hc)).mp he⟩

theorem first (hy : R.Test y) : R.bent y 1 = R.shared := by
  have h := R.kl
  have hh : 1 ∈ Icc 1 (depth R.k) := mem_Icc.mpr ⟨le_rfl,by unfold depth; exact Nat.one_le_pow _ _ (by omega)⟩
  refine Subset.antisymm (fun d hd => (R.bend_short hy hh hd).1) ?_
  intro d hd
  obtain ⟨ha,hs,he⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨ha,hs,by simpa using R.common_dvd hy he⟩

theorem all_counts (hy : R.Test y) (hj : 0 < j) :
    #(FixedShifts.hits R.E R.A (y+j)) = R.corrected y j + if j=1 then #R.shared else 0 := by
  rw [R.separate hy hj,corrected]
  split
  · subst j
    rw [R.first hy,add_zero]
  · rw [add_zero]

theorem direct_short (hy : R.Test y) (hj : j ∈ Icc 1 (depth R.k))
    (hd : d ∈ R.direct y j) : d ∣ j ∨ (y+j)/d ∣ j := by
  obtain ⟨ha,hs,he⟩ := mem_filter.mp hd
  obtain ⟨t,ht,hu⟩ := hy.2
  rcases R.plain d ha hs with hm|hm
  · exact Schedule.split R.start ht hu hj he hm
  exact Or.inr (short_factor (R.F.block R.start) ht hu hj (Nat.div_dvd_of_dvd he)
    (hm y hy.1 j (mem_Icc.mp hj).2))

theorem small_mult (hy : R.Test y) (hj : j ∈ Icc 1 (depth R.k)) : j ∣ y := by
  obtain ⟨t,ht,hu⟩ := hy.2
  have hx := small_index (mem_Icc.mp ht).2 (mem_Icc.mp hj).2
  have hb := (Nat.le_mul_of_pos_left j (mem_Icc.mp ht).1).trans hx.le
  have he := multiple_test (R.F.block R.start) ht
    (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,by omega⟩ : j ∈ Icc 1 (2*size R.k))
  rw [show R.F.U R.i = _ from hu] at he
  exact Nat.dvd_of_mul_dvd_mul_left (mem_Icc.mp ht).1 he

end Trial
end FixedShifts.Screen
