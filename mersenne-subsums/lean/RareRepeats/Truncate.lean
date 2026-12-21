module

public import RareRepeats.Charge

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open RareRepeats.Path

def total (f : ℕ → ℝ) (b : ℕ → Bool) := ∑' i, Path.take f b i

theorem qsum : Summable q :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem qtail (n : ℕ) : (∑' i, q (i+(n+1))) = q n := by
  unfold q
  simp_rw [pow_add]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num),pow_succ]
  ring

variable {f : ℕ → ℝ} {b : ℕ → Bool}

theorem truncate (hs : Summable f) (hz : b 0 = false) (i : ℕ) :
    total f b - tab f b i = ∑' j, Path.take f b (j+(i+1)) := by
  have ht : Summable (Path.take f b) := by
    apply (hs.indicator {i | b i = true}).congr
    intro i
    simp [Path.take,Set.indicator]
  rw [total,← ht.sum_add_tsum_nat_add (i+1)]
  rw [show range (i+1) = Icc 0 i by ext j;simp, ←add_sum_Ioc_eq_sum_Icc (Nat.zero_le i)]
  simp [Path.take,hz,tab,cost]

theorem tail_est (hf : Weight f) (hs : Summable f) (hz : b 0 = false)
    (he : Endless b) (i : ℕ) :
    0 < total f b - tab f b i ∧ total f b - tab f b i ≤ 2*q i := by
  rw [truncate hs hz]
  have hn (j : ℕ) : 0 ≤ Path.take f b (j+(i+1)) := by
    unfold Path.take
    split
    · exact (hf _ (by omega)).1.le
    · exact le_rfl
  have hl (j : ℕ) : Path.take f b (j+(i+1)) ≤ 2*q (j+(i+1)) := by
    unfold Path.take
    split
    · exact (hf _ (by omega)).2.1
    · exact mul_nonneg (by norm_num) (qp _).le
  have hu := ((summable_nat_add_iff (i+1)).mpr qsum).mul_left (2:ℝ)
  have ht := Summable.of_nonneg_of_le hn hl hu
  constructor
  · obtain ⟨j,hj,h⟩ := he i
    apply lt_of_lt_of_le _ (ht.le_tsum (j-(i+1)) (fun k _ => hn k))
    rw [Nat.sub_add_cancel hj,Path.take,ite_eq_left h]
    exact (hf j (by omega)).1
  · have hx := ht.tsum_le_tsum hl hu
    rwa [tsum_mul_left,qtail] at hx

theorem Desert.late (hd : Desert b) (i : ℕ) : ∃ j, i < j ∧ b j = false := by
  obtain ⟨n,hn,_,h⟩ := hd 2 (i+1)
  exact ⟨n+1,by omega,h _ (by omega) (by omega)⟩

theorem strict_tail (hz : b 0 = false) (hd : Desert b) (i : ℕ) :
    total q b - tab q b i < q i := by
  rw [truncate qsum hz,← qtail i]
  have ht : Summable (Path.take q b) := by
    apply (qsum.indicator {i | b i = true}).congr
    intro i
    simp [Path.take,Set.indicator]
  have hle (j : ℕ) : Path.take q b (j+(i+1)) ≤ q (j+(i+1)) := by
    unfold Path.take
    split
    · exact le_rfl
    · exact (qp _).le
  obtain ⟨j,hj,h⟩ := hd.late i
  have hu : Path.take q b (j-(i+1)+(i+1)) < q (j-(i+1)+(i+1)) := by
    rw [Nat.sub_add_cancel hj,Path.take,ite_eq_right (by simp [h])]
    exact qp _
  exact ((summable_nat_add_iff _).mpr ht).tsum_lt_tsum hle hu
    ((summable_nat_add_iff _).mpr qsum)

theorem tab_stable {i t : ℕ} (hit : i ≤ t) (h : ∀ j, i < j → j ≤ t → b j = false) :
    tab f b t = tab f b i := by
  unfold tab
  rw [cost_join _ (Nat.zero_le _) hit]
  have hu : cost (Path.take f b) i t = 0 := sum_eq_zero fun j hj => by
    simp [Path.take,h j (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2]
  rw [hu,add_zero]

end RareRepeats
