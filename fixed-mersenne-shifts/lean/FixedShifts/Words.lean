module
public import FixedShifts.Copies
public import FixedShifts.Restore

@[expose] public section
noncomputable section
namespace FixedShifts.Words
open Finset
open scoped Classical

abbrev Word := ℝ → ℕ → Prop

def beta : ℝ := (∑' a, weight ordinary a) - 1

theorem beta_lt : beta < 5/8 := by
  have hg := gap ordinary 5
  have ht := (conv ordinary).sum_add_tsum_nat_add 6
  have hs : (∑ i ∈ range 6, weight ordinary i) + weight ordinary 5 < 1 + 5/8 := by
    norm_num [sum_range_succ,weight,ordinary]
  unfold beta
  change (∑' i, weight ordinary (i+6)) < _ at hg
  linarith

def cap (p : ℕ × ℕ) := unitAt ((p.1+1)*(p.2+1))

theorem space (a : ℕ) : HasSum (fun j => cap (a,j)) (weight ordinary a) := by
  have hl := unit_lt (Nat.succ_pos a)
  have h : unitAt (a+1) * (1-unitAt (a+1))⁻¹ = weight ordinary a := by
    have hh := large a
    simp only [unitAt,weight,ordinary,Bool.false_eq_true,and_false,ite_false]
    field_simp
  rw [← h]
  refine ((hasSum_geometric_of_lt_one (unit_pos _).le hl).mul_left _).congr_fun fun j => ?_
  change unitAt ((a+1)*(j+1)) = _
  rw [Nat.mul_succ,unit_mul,mul_comm]
  simp [unitAt,pow_mul]

theorem full : Summable cap := (summable_prod_of_nonneg (f:=cap) (fun p => (unit_pos _).le)).mpr
  ⟨fun a => (space a).summable,by simp_rw [fun a => (space a).tsum_eq]; exact conv ordinary⟩

theorem total : ∑' p, cap p = 1+beta := by
  rw [full.tsum_prod]
  simp_rw [fun a => (space a).tsum_eq]
  unfold beta
  ring

variable (W : Word) (z : ℝ)

def part (p : ℕ × ℕ) : ℝ := if W (z/(p.1+1)) (p.2+1) then cap p else 0
def score := ∑' p, part W z p
def row (a : ℕ) := ∑' j, part W z (a,j)

theorem bounds (p : ℕ × ℕ) : 0 ≤ part W z p ∧ part W z p ≤ cap p := by
  have h : 0 ≤ cap p := (unit_pos _).le
  unfold part
  split <;> simp [h]

theorem finite : Summable (part W z) :=
  Summable.of_nonneg_of_le (fun p => (bounds W z p).1) (fun p => (bounds W z p).2) full

theorem rows (a : ℕ) : Summable (fun j => part W z (a,j)) :=
  Summable.of_nonneg_of_le (fun _ => (bounds W z _).1)
    (fun _ => (bounds W z _).2) (space a).summable

theorem row_sum : HasSum (row W z) (score W z) :=
  (finite W z).hasSum.prod_fiberwise (fun a => (rows W z a).hasSum)

theorem row_nonneg (a : ℕ) : 0 ≤ row W z a := tsum_nonneg fun _ => (bounds _ _ _).1
theorem single (a : ℕ) : row W z a ≤ score W z :=
  (row_sum W z).tsum_eq ▸ (row_sum W z).summable.le_tsum a (fun i _ => row_nonneg W z i)
theorem lower : 0 ≤ score W z := tsum_nonneg fun _ => (bounds _ _ _).1
theorem upper : score W z ≤ 1+beta :=
  total ▸ (finite W z).tsum_le_tsum (fun p => (bounds _ _ p).2) full

def flip : Word := fun v j => ¬W v j
theorem flip_add : score (flip W) z + score W z = 1 + beta := by
  rw [score,score,← (finite _ _).tsum_add (finite _ _),← total]
  apply tsum_congr
  intro p
  by_cases h : W (z/(p.1+1)) (p.2+1) <;> simp [part,flip,h]

def invert : Word := fun v j => v < 1 ∧ ¬W v j

theorem flip_same (hz : z < 1) : score (invert W) z + score W z = 1 + beta := by
  rw [← flip_add W z]
  congr 1
  apply tsum_congr
  intro p
  have h : z / (p.1+1) < 1 := (div_lt_iff₀ (by positivity : (0:ℝ) < p.1+1)).mpr
    (by linarith [Nat.cast_nonneg (α:=ℝ) p.1])
  simp only [part,invert,flip,h,true_and]
  split <;> simp_all

theorem zero_row (h : ∀ j, ¬W z j) : row W z 0 = 0 := by
  simp [row,part,h]

theorem tail (h : ∀ j, ¬W z j) : HasSum (fun a => row W z (a+1)) (score W z) := by
  simpa [zero_row W z h] using (hasSum_nat_add_iff' 1).mpr (row_sum W z)

theorem high_cap (h : ∀ j, ¬W z j) : score W z ≤ beta := by
  have hs : HasSum (fun a => weight ordinary (a+1)) beta := by
    simpa [beta,show weight ordinary 0 = 1 by norm_num [weight,ordinary]] using (hasSum_nat_add_iff' 1).mpr (conv ordinary).hasSum
  rw [← (tail W z h).tsum_eq,← hs.tsum_eq]
  refine (tail W z h).summable.tsum_le_tsum (fun a => ?_) hs.summable
  rw [← (space (a+1)).tsum_eq]
  exact (rows _ _ _).tsum_le_tsum (fun j => (bounds W z _).2) (space _).summable

theorem flip_high (hz : 1 ≤ z) (ht : z < 2) (h : ∀ j, ¬W z j) :
    score (invert W) z + score W z = beta := by
  have hi : ∀ j, ¬invert W z j := fun _ hb => hz.not_gt hb.1
  have hs : HasSum (fun a => weight ordinary (a+1)) beta := by
    simpa [beta,show weight ordinary 0 = 1 by norm_num [weight,ordinary]] using (hasSum_nat_add_iff' 1).mpr (conv ordinary).hasSum
  apply HasSum.unique ((tail _ _ hi).add (tail _ _ h))
  refine hs.congr_fun fun a => ?_
  rw [row,row,← (rows _ _ _).tsum_add (rows _ _ _),← (space (a+1)).tsum_eq]
  apply tsum_congr
  intro j
  have hl : z / (↑(a+1:ℕ)+1) < 1 := (div_lt_iff₀ (by positivity : (0:ℝ) < ↑(a+1:ℕ)+1)).mpr
    (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) a])
  by_cases ha : W (z / (↑(a+1:ℕ)+1)) (j+1) <;>
    simp only [part,invert,hl,true_and,ha,not_true_eq_false,not_false_eq_true,ite_true,
      ite_false,add_zero,zero_add]

end FixedShifts.Words
