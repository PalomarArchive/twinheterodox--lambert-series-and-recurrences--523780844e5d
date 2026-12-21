module

public import FormPrimes.Power.Matched

@[expose] public section
noncomputable section
namespace PowerClasses.Lines
open Finset
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

def onLine (w z : F × F) := z.2 = w.1*z.1+w.2

def entry (w z : F × F) : ℝ := if onLine w z then 1 else 0

def count (S : Finset (F × F)) (w : F × F) := ∑ z ∈ S, entry w z

theorem total (z : F × F) : ∑ w, entry w z = (Fintype.card F:ℝ) := by
  rw [Fintype.sum_prod_type]
  have he (a : F) : (∑ b : F, entry (a,b) z) = 1 := by
    simp only [entry,onLine,← sub_eq_iff_eq_add',Fintype.sum_ite_eq]
  simp [he]

theorem cross {z t : F × F} (h : t ≠ z) : ∑ w, entry w z * entry w t ≤ 1 := by
  let U := univ.filter (fun w => onLine w z ∧ onLine w t)
  have he : (∑ w, entry w z * entry w t) = U.card := by
    rw [show U = _ from rfl,← sum_boole]
    apply sum_congr rfl
    intro w _
    unfold entry; split_ifs <;> simp_all
  rw [he]
  suffices U.card ≤ 1 by exact_mod_cast this
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨h1,h2⟩ := (mem_filter.mp ha).2
  obtain ⟨h3,h4⟩ := (mem_filter.mp hb).2
  unfold onLine at h1 h2 h3 h4
  have hd : t.1 - z.1 ≠ 0 := sub_ne_zero.mpr (fun hx =>
    h (Prod.ext hx (by rw [h2,hx,← h1])))
  have h5 : a.1 = b.1 := by
    apply mul_right_cancel₀ hd
    linear_combination h1 - h2 - h3 + h4
  exact Prod.ext h5 (by rw [h5] at h1; exact add_left_cancel (h1.symm.trans h3))

theorem square (S : Finset (F × F)) :
    ∑ w, count S w ^ 2 ≤ S.card * (Fintype.card F:ℝ) + (S.card:ℝ)^2 := by
  have hm (w : F × F) : count S w ^ 2 = ∑ z ∈ S, ∑ t ∈ S, entry w z * entry w t := by
    rw [count,sq,sum_mul]; simp_rw [mul_sum]
  simp_rw [hm]
  rw [sum_comm]
  calc
    _ ≤ ∑ _z ∈ S, ((Fintype.card F:ℝ)+S.card) := by
      refine sum_le_sum fun z hz => ?_
      rw [sum_comm]
      have he : (Fintype.card F:ℝ)+S.card =
          ∑ t ∈ S, ((if z = t then (Fintype.card F:ℝ) else 0) + 1) := by
        simp [sum_add_distrib,hz]
      rw [he]
      refine sum_le_sum fun t _ => ?_
      by_cases h : t = z
      · subst t
        have hid (w : F × F) : entry w z * entry w z = entry w z := by
          unfold entry
          split <;> simp
        simp [hid,total]
      simpa [Ne.symm h] using cross h
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem variance (S : Finset (F × F)) :
    ∑ w, ((Fintype.card F:ℝ)*count S w - S.card)^2 ≤
      (Fintype.card F:ℝ)^3*S.card := by
  have he : ∑ w, count S w = (S.card:ℝ)*Fintype.card F := by
    unfold count
    rw [sum_comm]
    simp [total]
  simp_rw [sub_sq,mul_pow,← mul_assoc]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,← mul_sum,he,sum_const,
    card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left (square S)
    (sq_nonneg (Fintype.card F:ℝ))]

theorem rich (S T : Finset (F × F)) (R : ℕ)
    (hr : 2*Fintype.card F*R ≤ S.card)
    (ht : 4*Fintype.card F^3 < T.card*S.card) :
    ∃ w ∈ T, R < (S.filter (onLine w)).card := by
  by_contra! h
  have hs : 0 < S.card := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt ht)
  have hlo : ∑ w ∈ T, ((S.card:ℝ)/2)^2 ≤
      ∑ w ∈ T, ((Fintype.card F:ℝ)*count S w - S.card)^2 := by
    refine sum_le_sum fun w hw => ?_
    rw [count,entry_sum]
    have h1 : (Fintype.card F:ℝ)*(S.filter (onLine w)).card ≤
        (Fintype.card F:ℝ)*R := by gcongr; exact h w hw
    have h2 : 2*(Fintype.card F:ℝ)*R ≤ S.card := by exact_mod_cast hr
    rw [← neg_sq ((Fintype.card F:ℝ)*_ - _)]
    gcongr
    linarith
  have hhu := hlo.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sq_nonneg _)).trans (variance S))
  rw [sum_const,nsmul_eq_mul] at hhu
  have h3 : 4*(Fintype.card F:ℝ)^3 < (T.card:ℝ)*S.card := by exact_mod_cast ht
  linarith only [mul_lt_mul_of_pos_right h3 (Nat.cast_pos.mpr hs),hhu]
where
  entry_sum (w : F × F) : ∑ z ∈ S, entry w z = ((S.filter (onLine w)).card:ℝ) :=
    sum_boole _ _

end PowerClasses.Lines
