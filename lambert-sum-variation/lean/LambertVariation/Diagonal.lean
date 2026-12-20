module

public import LambertVariation.Regular

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

variable {k R : ℕ} {w v : Test (Fin k)}

def total (x : Fin k → ℕ) := ∑ i, x i
def onDiag (z : ℕ) (w : Test (Fin k)) : Test (Fin k) := fun x => mark (total x = z)*w x

theorem total_unique {x y : Fin k → ℕ} (i : Fin k) (he : total x = total y)
    (h : ∀ j, j ≠ i → x j = y j) : x i = y i := by
  rw [total,total,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ y (mem_univ i)] at he
  have hh : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j :=
    sum_congr rfl fun j hj => h j (mem_erase.mp hj).1
  rw [hh] at he
  exact add_right_cancel he

theorem mean_as (w : Test (Fin k)) (R : ℕ) :
    mean R w = 𝔼 x : Fin k → Fin R, w (point x) := by
  unfold mean
  congr 2; exact Subsingleton.elim _ _

theorem slide_diag [NeZero R] (x : Fin k → Fin R) (i : Fin k) (z : ℕ)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ x y, (∀ j, j ≠ i → x j = y j) → w x = w y) :
    ∑ r : Fin R, onDiag z w (point (x+Pi.single i r)) ≤ w (point x) := by
  have hh (r : Fin R) (j : Fin k) (he : j ≠ i) :
      point (x+Pi.single i r) j = point x j := by
    simp [point,Pi.single_eq_of_ne he]
  have eqn (r : Fin R) : onDiag z w (point (x+Pi.single i r)) =
      mark (total (point (x+Pi.single i r)) = z)*w (point x) := by
    rw [onDiag,h _ _ (hh r)]
  simp_rw [eqn]
  rw [← sum_mul]
  apply mul_le_of_le_one_left (hw _)
  by_cases h₀ : ∃ r : Fin R, total (point (x + Pi.single i r)) = z
  · obtain ⟨r,hr⟩ := h₀
    rw [sum_eq_single_of_mem r (mem_univ _) (fun s _ hs => ?_),mark_yes hr]
    exact mark_no (fun he => hs (by
      have hx := total_unique i (he.trans hr.symm) fun j hj => (hh s j hj).trans (hh r j hj).symm
      exact add_left_cancel (show x i+s = x i+r from Fin.ext (by simpa [point] using hx))))
  · push Not at h₀
    rw [sum_eq_zero fun r _ => mark_no (h₀ r)]
    exact zero_le_one

theorem diagonal_le (hr : 0 < R) (i : Fin k) (z : ℕ) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x y, (∀ j, j ≠ i → x j = y j) → w x = w y) :
    (R:ℝ)*mean R (onDiag z w) ≤ mean R w := by
  let : NeZero R := ⟨hr.ne'⟩
  have he (r : Fin R) :
      mean R (onDiag z w) = 𝔼 x : Fin k → Fin R, onDiag z w (point (x + Pi.single i r)) :=
    (mean_as _ _).trans <|
    Fintype.expect_equiv (Equiv.addRight (Pi.single i r)).symm _ _ fun x => by
      simp [Equiv.addRight]
  have hh : (R:ℝ)*mean R (onDiag z w) = ∑ _r : Fin R, mean R (onDiag z w) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hh]
  conv_lhs => enter [2,r];rw [he r]
  rw [← expect_sum_comm]
  rw [mean_as]
  exact expect_le_expect fun x _ => slide_diag x i z hw h

theorem diag_bound (hr : 0 < R) (i : Fin k) (z : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x : Fin k → Fin R, w (point x) ≤ mark (total (point x)=z)*a) :
    (R:ℝ)*mean R w ≤ a := by
  have he := diagonal_le (w:=fun _ => a) hr i z (fun _ => ha) (fun _ _ _ => rfl)
  let : NeZero R := ⟨hr.ne'⟩
  have hh : mean R (fun _ : Fin k → ℕ => a) = a := (mean_as _ _).trans (expect_const univ_nonempty _)
  rw [hh] at he
  rw [mean_as];rw [mean_as] at he
  exact (mul_le_mul_of_nonneg_left (expect_le_expect (fun x _ => h x))
    (Nat.cast_nonneg R)).trans he

theorem cannot_delete {g : Fin k → Test (Fin k)} {d : Fin k → (Fin k → ℕ) → Prop}
    (hr : 0 < R) (z : ℕ) {ε : ℝ} (hg : Ignores g) (hd : Ignores d)
    (hn : ∀ i x, 0 ≤ g i x)
    (ha : ∀ x : Fin k → Fin R, total (point x)=z → ∀ i, g i (point x) = w (point x))
    (hb : (k:ℝ)*ε < R*mean R (onDiag z w))
    (hc : ∀ x : Fin k → Fin R, ∃ j, d j (point x))
    (he : ∀ j, mean R (fun x => g j x * mark (d j x)) ≤ ε) : False := by
  let u (i : Fin k) : Test (Fin k) := fun x => g i x*mark (d i x)
  have hu (i) (x) : 0 ≤ u i x := mul_nonneg (hn _ _) (mark_nn _)
  have hs : mean R (onDiag z w) ≤ ∑ i, mean R (onDiag z (u i)) := by
    unfold mean
    rw [← expect_sum_comm]
    apply expect_le_expect
    intro x _
    obtain ⟨i,hi⟩ := hc x
    refine le_trans ?_ (single_le_sum (f:=fun j => onDiag z (u j) (point x))
      (fun j _ => mul_nonneg (mark_nn _) (hu _ _)) (mem_univ i))
    by_cases h : total (point x) = z
    · unfold onDiag u; rw [mark_yes hi,mul_one,ha x h i]
    simp only [onDiag,mark_no h,zero_mul,le_refl]
  apply hb.not_ge
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg R)).trans ?_
  rw [mul_sum]
  have hh : (k:ℝ)*ε = ∑ _i : Fin k, ε := by simp
  rw [hh]
  exact sum_le_sum fun i _ => (diagonal_le hr i z (hu i) (fun x y h => by
    unfold u;rw [hg i x y h,hd i x y h])).trans (he i)

end LambertVariation.Mesh
