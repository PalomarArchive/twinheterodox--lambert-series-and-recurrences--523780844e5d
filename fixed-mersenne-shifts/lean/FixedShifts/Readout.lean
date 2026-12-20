module
public import FixedShifts.Counts

@[expose] public section
noncomputable section
namespace FixedShifts.Screen.Trial
open Finset
open scoped Classical
variable {x : ℝ} (R : Trial x) {y j : ℕ}

def discrepancy (y : ℕ) := 2^y * (FixedShifts.amount R.E R.A - x / 2^R.m)
def term (y j : ℕ) := (R.corrected y (j+1):ℝ) * unitAt (j+1)
def value (y : ℕ) := ∑' j, R.term y j
def net (y : ℕ) := R.value y - R.discrepancy y

theorem readout (hy : R.Test y) : Summable (R.term y) ∧
    ∃ r : ℕ, R.net y = 2^y * (x / 2^R.m) - (#R.shared:ℝ)/2 - r := by
  obtain ⟨r,hr⟩ := read_sum R.E (fun d hd => R.sz hd) y
  have h : HasSum (R.term y) (2^y * FixedShifts.amount R.E R.A - r - (#R.shared:ℝ)/2) := by
    refine (hr.sub (hasSum_ite_eq (0:ℕ) ((#R.shared:ℝ)/2))).congr_fun ?_
    intro b
    simp only [term,R.all_counts hy (Nat.succ_pos b)]
    by_cases hb : b = 0
    · simp [hb,unitAt]; ring
    · simp [hb]
  refine ⟨h.summable,r,?_⟩
  rw [net,value,h.tsum_eq,discrepancy]
  ring

theorem error_le (hy : y+2 ≤ 2*R.n) :
    0 ≤ R.discrepancy y ∧ R.discrepancy y ≤ unitAt (2*R.n-2-y) := by
  have hs := R.sz R.app.last
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr R.app.above),?_⟩
  have ha := approximation R.E (R.n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ R.n)] at ha
  refine (mul_le_mul_of_nonneg_left (R.app.close.le.trans ha.2)
    (by positivity : (0:ℝ) ≤ 2^y)).trans ?_
  rw [← pow_mul,show (R.n-1)*2=y+(2*R.n-2-y) by omega,pow_add,unitAt]
  field_simp
  exact le_rfl

theorem last_before (hy : R.n ≤ y) (ht : y+2 ≤ 2*R.n) :
    ∑ l ∈ range y, (if FixedShifts.hit R.E R.n (l+1) then unitAt (l+1) else 0) = unitAt R.n := by
  have hs := R.sz R.app.last
  rw [sum_eq_single_of_mem (R.n-1) (mem_range.mpr (by omega))]
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ R.n)]
    exact ite_eq_left ((hit_iff hs).mpr ⟨0,by simp⟩)
  intro l hl hn
  apply ite_eq_right
  rw [hit_iff hs]
  rintro ⟨b,hb⟩
  have := mem_range.mp hl
  cases b with
  | zero => simp at hb; omega
  | succ b =>
    have := shift_le R.E R.n
    rw [Nat.succ_mul] at hb
    omega

def finalTerm (y j : ℕ) :=
  if FixedShifts.hit R.E R.n (y+(j+1)) then unitAt (j+1) else 0

theorem last_sum (hy : R.n ≤ y) (ht : y+2 ≤ 2*R.n) :
    HasSum (R.finalTerm y) (2^y * (weight R.E (R.n-1) - unitAt R.n)) := by
  have h := (hasSum_nat_add_iff' y).mpr (weight_expansion R.E (R.sz R.app.last))
  rw [R.last_before hy ht] at h
  refine (h.mul_left (2^y)).congr_fun ?_
  intro b
  rw [show b+y+1=y+(b+1) by omega,finalTerm]
  split
  · rw [unit_mul y,show unitAt y = 1/2^y from rfl]
    field_simp
  · simp

theorem kept (hy : R.Test y) (b : ℕ) : R.finalTerm y b ≤ R.term y b := by
  unfold finalTerm term
  split
  · rename_i h
    have hn : 1 ≤ R.corrected y (b+1) := by
      have hl := hy.pos
      obtain ⟨_,hd⟩ := h
      rcases Nat.eq_zero_or_pos (shift R.E R.n) with he|he
      · rw [he,Nat.sub_zero,Nat.sub_zero] at hd
        exact (card_pos.mpr ⟨R.n,mem_filter.mpr ⟨R.app.last,he,hd⟩⟩ :
          0 < #(R.direct y (b+1))).trans_le (Nat.le_add_right _ _)
      have hu := le_antisymm (shift_le R.E R.n) he
      rw [hu] at hd
      have hd' : R.n ∈ R.bent y (b+1) := mem_filter.mpr ⟨R.app.last,hu,hd⟩
      have hb : b+1 ≠ 1 := by
        intro he'
        rw [he',R.first hy] at hd'
        exact R.early.not_ge (mem_filter.mp hd').2.2.1
      rw [corrected,ite_eq_right hb]
      exact (card_pos.mpr ⟨R.n,hd'⟩).trans_le (Nat.le_add_left _ _)
    exact le_mul_of_one_le_left (unit_pos _).le (by exact_mod_cast hn)
  · exact mul_nonneg (Nat.cast_nonneg _) (unit_pos _).le

theorem strict (hy : R.Test y) (hn : R.n ≤ y) (ht : y+2 ≤ 2*R.n) : 0 < R.net y := by
  have h := R.last_sum hn ht
  exact sub_pos.mpr ((mul_lt_mul_of_pos_left R.app.close (by positivity : (0:ℝ) < 2^y)).trans_le
    (h.tsum_eq ▸ h.summable.tsum_le_tsum (R.kept hy) (R.readout hy).1))

end FixedShifts.Screen.Trial
