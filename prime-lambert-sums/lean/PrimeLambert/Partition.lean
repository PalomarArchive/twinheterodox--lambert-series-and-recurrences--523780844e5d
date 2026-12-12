module

public import PrimeLambert.Series

@[expose] public section
noncomputable section
namespace PrimeLambert
open Finset


theorem combine {ι : Type} [Fintype ι] (d a : ι → ℕ) (c : ι → ℚ) :
    ∑ i, (c i : ℝ) * classSum (d i) (a i) =
    series (fun p => (weight d a c p : ℝ)) := by
  let F := fun i p => (c i : ℝ) * ((if p % d i = a i then 1 else 0 : ℝ) * kernel p)
  have h : ∀ i ∈ univ, Summable (F i) :=
    fun i _ => (class_convergence (d i) (a i)).mul_left _
  calc
    _ = ∑ i, ∑' p, F i p := by simp only [F, tsum_mul_left, classSum, series]
    _ = ∑' p, ∑ i, F i p := (Summable.tsum_finsetSum h).symm
    _ = _ := by
      apply tsum_congr; intro p
      change _ = (weight d a c p : ℝ) * kernel p
      rw [weight, Rat.cast_sum, Finset.sum_mul]
      apply sum_congr rfl; intro i _
      by_cases e : p % d i = a i <;> simp [F, e]

def liftWeight (d : ℕ) (c : ℕ → ℚ) (p : ℕ) : ℚ :=
  if p % d ∈ reduced d then c (p % d) else 0

theorem on_classes (d : ℕ) (c : ℕ → ℚ) :
    ∑ a ∈ reduced d, (c a : ℝ) * classSum d a =
    series (fun p => (liftWeight d c p : ℝ)) := by
  let F := fun a p => (c a : ℝ) * ((if p % d = a then 1 else 0 : ℝ) * kernel p)
  have h : ∀ a ∈ reduced d, Summable (F a) :=
    fun a _ => (class_convergence d a).mul_left _
  calc
    _ = ∑ a ∈ reduced d, ∑' p, F a p := by simp only [F, tsum_mul_left, classSum, series]
    _ = ∑' p, ∑ a ∈ reduced d, F a p := (Summable.tsum_finsetSum h).symm
    _ = _ := by
      apply tsum_congr; intro p
      simp [F, liftWeight, ite_mul, mul_ite, apply_ite Rat.cast]

theorem on_classes_summable (d : ℕ) (c : ℕ → ℚ) :
    Summable (fun p => (liftWeight d c p : ℝ) * kernel p) := by
  apply convergence _ (∑ a ∈ reduced d, |(c a : ℝ)|)
  intro p
  unfold liftWeight
  split
  next h => exact single_le_sum (f := fun a => |(c a : ℝ)|) (by intros; positivity) h
  next => simp only [Rat.cast_zero, abs_zero]; positivity

theorem decompose (D : ℕ) (hD : 0 < D) (w : ℕ → ℚ) (hw : ∀ p, w (p % D) = w p) :
    series (fun p => (w p : ℝ)) =
    (∑ b ∈ reduced D, (w b : ℝ) * classSum D b) + (exceptional D w : ℝ) := by
  let e := fun p => if p ∈ D.primeFactors then (w p : ℝ) / (2^p - 1) else 0
  have he : Summable e :=
    summable_of_ne_finset_zero (s := D.primeFactors) (fun p hp => ite_eq_right hp)
  have h : (exceptional D w : ℝ) = ∑' p, e p := by
    rw [tsum_eq_sum (s := D.primeFactors) (fun p hp => show e p = 0 from ite_eq_right hp),
      exceptional, Rat.cast_sum]
    exact sum_congr rfl fun p hp => by simp only [e, ite_eq_left hp]; push_cast; rfl
  rw [on_classes, h, series, series, ← (on_classes_summable D w).tsum_add he]
  apply tsum_congr; intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ D <;>
      simp [liftWeight, reduced_iff p D hD, hp.coprime_iff_not_dvd, hd, hw,
        kernel, hp, e, Nat.mem_primeFactors, hD.ne', div_eq_mul_inv]
  · simp [kernel, hp, e, Nat.mem_primeFactors]

theorem refinement {ι : Type} [Fintype ι] (d a : ι → ℕ) (c : ι → ℚ)
    (D : ℕ) (hD : 0 < D) (hd : ∀ i, d i ∣ D) :
    ∑ i, (c i : ℝ) * classSum (d i) (a i) =
      (∑ b ∈ reduced D, (weight d a c b : ℝ) * classSum D b) +
        (exceptional D (weight d a c) : ℝ) := by
  rw [combine]
  exact decompose D hD _ fun p => sum_congr rfl fun i _ => by rw [Nat.mod_mod_of_dvd p (hd i)]

end PrimeLambert
