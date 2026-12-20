module

public import ReciprocalMass.Lists

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical Topology

def mark (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem mark_yes {P : Prop} (h : P) : mark P = 1 := ite_eq_left h
@[simp] theorem mark_no {P : Prop} (h : ¬ P) : mark P = 0 := ite_eq_right h
theorem mark_nn (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num

theorem mark_le {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · rw [mark_yes hp,mark_yes (h hp)]
  · rw [mark_no hp]; exact mark_nn Q

theorem count_mark {ι : Type} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∑ i ∈ s, mark (P i) = (#(s.filter P):ℝ) := by
  trans ∑ i ∈ s, if P i then (1:ℝ) else 0
  · exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [mark,h]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem divisible_count {I : Finset ℕ} {f : ℕ → ℕ} {w R : ℕ} (hw : 0 < w)
    (h : ∀ i ∈ I, 0 < f i ∧ f i ≤ R) (hi : Set.InjOn f ↑I) :
    w * (∑ i ∈ I, mark (w ∣ f i)) ≤ (R:ℝ) := by
  rw [count_mark]
  let S := I.filter (fun i => w ∣ f i)
  have hcard : #S ≤ #(Icc 1 (R/w)) := by
    apply card_le_card_of_injOn (fun i => f i / w)
    · intro i hi
      obtain ⟨hi',hv⟩ := mem_filter.mp hi
      obtain ⟨hp,hu⟩ := h i hi'
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hv) hw, Nat.div_le_div_right hu⟩
    · intro i hi' j hj' he
      obtain ⟨hi'',hvi⟩ := mem_filter.mp hi'
      obtain ⟨hj'',hvj⟩ := mem_filter.mp hj'
      apply hi hi'' hj''
      simpa only [Nat.div_mul_cancel hvi, Nat.div_mul_cancel hvj] using congrArg (· * w) he
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hcard
  exact_mod_cast (Nat.mul_le_mul_left w hcard).trans (Nat.mul_div_le R w)

theorem rare_count {I : Finset ℕ} {f : ℕ → ℕ} {p M R : ℕ} (hp : p.Prime)
    (hM : 0 < M) (h : ∀ i ∈ I, 0 < f i ∧ f i ≤ R) (hi : Set.InjOn f ↑I) :
    M * (∑ i ∈ I, mark (M < part p (f i))) ≤ (R:ℝ) := by
  let w := p^(Nat.log p M+1)
  have hw : M < w := Nat.lt_pow_succ_log_self hp.one_lt _
  have hd (i) (hl : M < part p (f i)) : w ∣ f i := by
    have hh : Nat.log p M < (f i).factorization p := by
      by_contra! hn
      exact (not_le_of_gt hl) ((Nat.pow_le_pow_right hp.pos hn).trans
        (Nat.pow_log_le_self _ hM.ne'))
    exact (pow_dvd_pow p hh).trans (part_dvd ..)
  refine le_trans ?_ (divisible_count (hM.trans hw) h hi)
  exact mul_le_mul (by exact_mod_cast hw.le) (sum_le_sum fun i _ => mark_le (hd i))
    (sum_nonneg fun _ _ => mark_nn _) (by positivity)

namespace Record
variable {a : ℕ → ℤ} (r : Record a)

theorem lift_inj : Function.Injective r.lift := by
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left r.P_pos (Nat.add_left_cancel h)

theorem lift_bound {i N : ℕ} (hi : i < N) : r.lift i ≤ r.P*N := by
  have ha : r.A ≤ r.P := by have := r.midpoint; omega
  have he := Nat.mul_le_mul_left r.P (show i+1 ≤ N from hi)
  rw [Nat.mul_succ] at he
  unfold lift
  omega

theorem rare_lift {s J N : ℕ} (hs : s ≤ J) (hJ : J ≤ N) :
    ∑ i ∈ range N, mark (8*r.P*(s+1)^2 < part r.p (r.lift i+s)) ≤
      (N:ℝ)/4 * (1 / ((s:ℝ)+1)^2) := by
  have hP := r.P_pos
  have h := rare_count (I := range N) (f := fun i => r.lift i+s) (R := 2*r.P*N)
    (M := 8*r.P*(s+1)^2) r.prime (by positivity) (fun i hi => by
      have he := r.lift_bound (mem_range.mp hi)
      have hn := Nat.le_mul_of_pos_left N hP
      constructor
      · exact Nat.add_pos_left (r.lift_pos _) _
      · nlinarith) (fun i _ j _ he => r.lift_inj (Nat.add_right_cancel he))
  push_cast at h
  rw [← mul_div_assoc, mul_one,le_div_iff₀ (by positivity),← mul_le_mul_iff_right₀
    (show (0:ℝ) < 8*r.P by positivity)]
  linarith only [h]

end Record
end ReciprocalMass
