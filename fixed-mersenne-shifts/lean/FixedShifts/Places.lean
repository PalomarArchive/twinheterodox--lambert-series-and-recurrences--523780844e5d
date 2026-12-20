module
public import FixedShifts.Overlap

@[expose] public section
noncomputable section
namespace FixedShifts.Words
open Finset
open scoped Classical
variable (W : Word) (z : ℝ)

def place (j : ℕ) := (↑(#((j+1).divisors.filter fun (a : ℕ) => W (z/a) ((j+1)/a))) : ℝ) * unitAt (j+1)

def atPlace (a j : ℕ) :=
  if a+1 ∣ j+1 ∧ W (z/(↑a+1)) ((j+1)/(a+1)) then unitAt (j+1) else 0

theorem at_sum (a : ℕ) : HasSum (atPlace W z a) (row W z a) := by
  let g := fun j : ℕ => (a+1)*(j+1)-1
  have hg (j : ℕ) : g j + 1 = (a+1)*(j+1) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have inj : Function.Injective g := by
    intro i j hij
    have he := (hg i).symm.trans ((congrArg (·+1) hij).trans (hg j))
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) he)
  apply (inj.hasSum_iff ?_).mp
  · refine (rows W z a).hasSum.congr_fun fun j => ?_
    simp [atPlace,part,hg,cap]
  · intro j h
    unfold atPlace
    apply ite_eq_right
    rintro ⟨⟨b,hb⟩,_⟩
    cases b with
    | zero => simp at hb
    | succ b => exact h ⟨b,by unfold g; omega⟩

theorem place_sum (j : ℕ) : ∑' a, atPlace W z a j = place W z j := by
  let D := (j+1).divisors.filter fun (a : ℕ) => W (z/a) ((j+1)/a)
  have hm (a : ℕ) : a+1 ∈ D ↔ a+1 ∣ j+1 ∧ W (z/(↑a+1)) ((j+1)/(a+1)) := by
    simp [D,Nat.mem_divisors]
  have hf (a : ℕ) (ha : a ∉ D.image (·-1)) : atPlace W z a j = 0 := by
    exact ite_eq_right fun h => ha (mem_image.mpr ⟨a+1,(hm a).mpr h,rfl⟩)
  rw [tsum_eq_sum hf,sum_image]
  · change _ = (#D:ℝ)*unitAt (j+1)
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun a ha => ?_
    have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_filter.mp ha).1) (Nat.succ_pos j)
    exact ite_eq_left ((hm _).mp (by rwa [Nat.sub_add_cancel hp]))
  · intro a ha b hb he
    have := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_filter.mp ha).1) (Nat.succ_pos j)
    have := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hb).1) (Nat.succ_pos j)
    change a-1=b-1 at he
    omega

theorem placed : ∑' j, place W z j = score W z := by
  have hn : 0 ≤ Function.uncurry (atPlace W z) := by
    intro p
    change 0 ≤ atPlace W z p.1 p.2
    unfold atPlace
    split
    · exact (unit_pos _).le
    · exact le_rfl
  have h : Summable (Function.uncurry (atPlace W z)) := by
    refine (summable_prod_of_nonneg hn).mpr ⟨fun a => (at_sum W z a).summable,?_⟩
    change Summable fun a => ∑' j, atPlace W z a j
    simp_rw [fun a => (at_sum W z a).tsum_eq]
    exact (row_sum W z).summable
  have ht := h.tsum_comm
  simp_rw [place_sum,fun a => (at_sum W z a).tsum_eq] at ht
  exact ht.trans (row_sum _ _).tsum_eq

end FixedShifts.Words
