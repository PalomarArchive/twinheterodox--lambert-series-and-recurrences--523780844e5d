module

public import RareRepeats.Pick
public import RareRepeats.Scale

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
variable {f : ℕ → ℕ} {N k m : ℕ} {e : Bool} {α : ℝ}

theorem rec_sum (z : ℕ → ℤ) (v : ℕ → ℤ)
    (h : ∀ j, z (j+1) = 2*z j + v (j+1)) (J : ℕ) :
    q J * (z J:ℝ) = z 0 + cost (fun j => q j * (v j:ℝ)) 0 J := by
  induction J with
  | zero => simp [q]
  | succ J ih =>
    rw [cost_join _ (Nat.zero_le J) (Nat.le_succ J),cost_one,← add_assoc,← ih,qs,h]
    push_cast
    ring

def plain (H j : ℕ) : ℝ := ∑ a ∈ Ioc 1 H, if a ∣ j then 1 else 0

theorem plain_bound (H : ℕ) (hh : 1 ≤ H) :
    cost (fun j => q j * plain H j) 0 H ≤ 608/1000 := by
  unfold cost plain
  simp only [mul_sum]
  rw [sum_comm]
  have hc := cost_w hh
  unfold cost at hc
  refine (sum_le_sum (g:=w) ?_).trans ?_
  · intro a ha
    have ha' : 0 < a := by have := mem_Ioc.mp ha; omega
    have h1 := rec_sum (unit a) (fun j => if a ∣ j then 1 else 0) (fun _ => rfl) H
    simp only [unit,Int.cast_zero,zero_add,Int.cast_ite,Int.cast_one,cost] at h1
    rw [← h1]
    have h2 := congrArg (fun x => q H * x) (unit_split ha' H)
    have h3 : 0 ≤ rest a H := mul_nonneg (by positivity) (wn _)
    rw [←mul_assoc,show q H * 2^H = 1 by rw [qi]; field_simp, one_mul] at h2
    nlinarith [qp H]
  rw [hc]
  have hβ : R 1 ≤ 608/1000 := by
    rw [splitR 1,splitR 2,splitR 3,splitR 4,splitR 5]
    have h6 := half 6
    norm_num [w] at h6 ⊢
    linarith
  linarith [rn H]

theorem Failed.read (h : Failed N k m e α f) {Y : ℕ} (hy : k ≤ Y) (J : ℕ) :
    (2:ℝ)^Y * (value f m + bit e k) =
      whole f m k e Y + cost (fun j => q j * (column f 1 m (Y+j):ℝ)) 0 J +
        q J * resid f 1 m (Y+J) := by
  have h1 := rec_sum (fun j => whole f m k e (Y+j)) (fun j => column f 1 m (Y+j))
    (fun j => whole_step f m e (show k ≤ Y+j by omega)) J
  simp only [add_zero] at h1
  rw [← h1,←mul_add,← h.scaled le_rfl (show k ≤ Y+J by omega),pow_add,qi]
  field_simp

end Trial
end RareRepeats
