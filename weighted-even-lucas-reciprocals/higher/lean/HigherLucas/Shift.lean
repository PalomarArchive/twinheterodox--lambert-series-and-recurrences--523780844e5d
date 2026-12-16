module

public import HigherLucas.Waves

@[expose] public section
noncomputable section
namespace HigherLucas
open Real


variable {a : ℤ} {s : ℕ} {b l r : ℝ}

lemma left_drop :
    HasSum (leftWave b s a) l ↔ HasSum (leftWave b s (a-2)) (kernel s (b^a)-1-l) := by
  rw [← hasSum_nat_add_iff' (f:=leftWave b s a) 1]
  have h : (fun n ↦ leftWave b s a (n+1)) = fun n ↦ -leftWave b s (a-2) n := by
    funext n
    rw [leftWave, leftWave, pow_succ,
      show a - 2*(((n+1:ℕ):ℤ)) = a-2-2*n by omega]
    ring
  rw [h,Finset.sum_range_one,show leftWave b s a 0 = kernel s (b^a)-1 by simp [leftWave]]
  exact ⟨fun h ↦ by simpa only [neg_neg, neg_sub] using h.neg,
    fun h ↦ by simpa only [neg_sub] using h.neg⟩

lemma right_drop :
    HasSum (rightWave b s a) r ↔ HasSum (rightWave b s (a+2)) (kernel s (b^a)-r) := by
  rw [← hasSum_nat_add_iff' (f:=rightWave b s a) 1]
  have h : (fun n ↦ rightWave b s a (n+1)) = fun n ↦ -rightWave b s (a+2) n := by
    funext n
    rw [rightWave, rightWave, pow_succ,
      show a + 2*(((n+1:ℕ):ℤ)) = a+2+2*n by omega]
    ring
  rw [h,Finset.sum_range_one,show rightWave b s a 0 = kernel s (b^a) by simp [rightWave]]
  exact ⟨fun h ↦ by simpa only [neg_neg, neg_sub] using h.neg,
    fun h ↦ by simpa only [neg_sub] using h.neg⟩

def Shift (b : ℝ) (s : ℕ) (a : ℤ) (v : ℝ) :=
  ∃ L R : ℝ, HasSum (leftWave b s (a-2)) L ∧ HasSum (rightWave b s (a+2)) R ∧ R-L = v

lemma Shift.up {v : ℝ} (h : Shift b s a v) :
    Shift b s (a+2) (1-v-kernel s (b^a)+kernel s (b^(a+2))) := by
  obtain ⟨L,R,hl,hr,rfl⟩ := h
  have hh : HasSum (leftWave b s a) (kernel s (b^a)-1-L) :=
    left_drop.mpr (by rw [sub_sub_cancel]; exact hl)
  rw [Shift,add_sub_cancel_right]
  exact ⟨_,_,hh,right_drop.mp hr,by ring⟩

lemma Shift.down {v : ℝ} (h : Shift b s a v) :
    Shift b s (a-2) (1-v+kernel s (b^a)-kernel s (b^(a-2))) := by
  obtain ⟨L,R,hl,hr,rfl⟩ := h
  have hh : HasSum (rightWave b s a) (kernel s (b^a)-R) :=
    right_drop.mpr (by rw [sub_sub_cancel]; exact hr)
  rw [Shift,sub_add_cancel]
  exact ⟨_,_,left_drop.mp hl,hh,by ring⟩

end HigherLucas
