module
public import FixedShifts.Setting

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset Filter

structure Schedule where
  S : Setting
  K : ℕ → ℕ
  start : ℕ
  mono : Monotone K
  large : ∀ i ≥ start, 2000 ≤ K i
  ok : ∀ i ≥ start, S.Ready (K i) i

namespace Schedule
variable (F : Schedule)

def pick (i : ℕ) (D : Finset ℕ) :=
  if h : F.start ≤ i ∧ #D ≤ i*(3*i^3)
  then Classical.choose (Setting.make (F.large i h.1) (F.ok i h.1) h.2) else 0

def earlier : ℕ → Finset ℕ
  | 0 => ∅
  | i+1 =>
    let D := earlier i
    if F.start ≤ i then D ∪ bans (F.K i) (F.pick i D) else D

def U (i : ℕ) := F.pick i (F.earlier i)

theorem picked {i : ℕ} (hi : F.start ≤ i) (hd : #(F.earlier i) ≤ i*(3*i^3)) :
    Block (F.K i) i (F.S.W (F.K i)) (F.U i) ∧
      Safe (cut (F.K i) i) (size (F.K i)) (F.U i) (F.S.prohibited i (F.earlier i)) := by
  unfold U pick
  rw [dite_eq_left (And.intro hi hd)]
  exact Classical.choose_spec (Setting.make (F.large i hi) (F.ok i hi) hd)

theorem earlier_size (i : ℕ) : #(F.earlier i) ≤ i*(3*i^3) := by
  induction i with
  | zero => simp [earlier]
  | succ i ih =>
    rw [earlier]
    split
    · rename_i hi
      have h := (F.ok i hi).cost (F.picked hi ih).1
      refine (card_union_le _ _).trans ((Nat.add_le_add ih h).trans ?_)
      rw [← Nat.succ_mul]
      gcongr
      omega
    exact ih.trans (by gcongr <;> omega)

theorem block {i : ℕ} (hi : F.start ≤ i) :
    Block (F.K i) i (F.S.W (F.K i)) (F.U i) :=
  (F.picked hi (F.earlier_size i)).1

theorem safe {i : ℕ} (hi : F.start ≤ i) :
    Safe (cut (F.K i) i) (size (F.K i)) (F.U i) (F.S.prohibited i (F.earlier i)) :=
  (F.picked hi (F.earlier_size i)).2

theorem preceding {i j : ℕ} (hj : F.start ≤ j) (h : j < i) :
    bans (F.K j) (F.U j) ⊆ F.S.prohibited i (F.earlier i) := by
  have hm : Monotone F.earlier := by
    apply monotone_nat_of_le_succ
    intro n
    rw [earlier]
    split
    · exact subset_union_left
    exact Subset.rfl
  refine Subset.trans ?_ (Subset.trans (hm h) subset_union_left)
  rw [earlier]
  rw [ite_eq_left hj]
  exact subset_union_right

def list (i : ℕ) := changes (F.K i) i (F.U i)
def moved (d : ℕ) := ∃ i ≥ F.start, d ∈ F.list i

theorem moved_large {d : ℕ} (hd : F.moved d) : F.start < d ∧ 2 < d := by
  obtain ⟨i,hi,h⟩ := hd
  have := (changed h).1
  have := (F.ok i hi).level.2.1
  have := cut_two (F.K i) i
  omega

theorem fresh {d i : ℕ} (hi : F.start ≤ i) (hd : d ∈ F.list i) :
    ¬ (d-1).primeFactors ⊆ Icc 1 (F.S.R i) := by
  intro hs
  obtain ⟨h,x,hx,he,_⟩ := changed hd
  have hu := F.block hi
  have h₁ := (mem_Ico.mp hx).2
  have h₂ := (Nat.le_of_dvd (Nat.add_pos_left hu.positive _) he).trans ((F.ok i hi).last hu h₁)
  have := cut_two (F.K i) i
  have hm : d-1 ∈ smooth (F.S.R i) (ceilingExp i) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hs⟩
  exact (F.safe hi).past x h₁ d (mem_union_right _
    (mem_image.mpr ⟨d-1,hm,by omega⟩)) h he

theorem avoid_past {i j d x : ℕ} (hj : F.start ≤ j) (h : j < i)
    (hd : d ∈ bans (F.K j) (F.U j)) (hx : x < size (F.K i))
    (hcut : cut (F.K i) i < d) : ¬d ∣ F.U i + x :=
  (F.safe (hj.trans h.le)).past _ hx d (F.preceding hj h hd) hcut

end Schedule
end FixedShifts.Screen
