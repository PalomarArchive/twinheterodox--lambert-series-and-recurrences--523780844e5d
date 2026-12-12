module

public import PrimeLambert.Interpolation

@[expose] public section
noncomputable section
namespace PrimeLambert
open Finset


theorem av_linear {m : ℕ} (s : Finset ℕ) (c : Fin m → ℝ) (F : Fin m → ℕ → ℝ) :
    avg s (fun i => ∑ j, c j * F j i) = ∑ j, c j * avg s (F j) := by
  unfold avg
  rw [sum_comm, mul_sum]
  apply sum_congr rfl; intro j _
  rw [← mul_sum, mul_left_comm]

theorem linear_bound {m : ℕ} (c f : Fin m → ℝ) (e : ℝ) (h : ∀ i, |f i| ≤ e) :
    |∑ i, c i * f i| ≤ (∑ i, |c i|) * e := by
  rw [sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem covariance {m : ℕ} (z c : Fin m → ℝ)
    (hc : ∀ k : ℕ, k < m → ∑ j, c j * z j ^ k = (k : ℝ))
    (s t : Finset ℕ) (D E X Y : ℕ → ℕ) (e : ℝ)
    (hd : ∀ i ∈ s, D i < m) (he : ∀ i ∈ s, E i < m)
    (hx : ∀ i ∈ t, X i < m) (hy : ∀ i ∈ t, Y i < m)
    (h : ∀ j k, |avg t (fun i =>
      centeredPower (z j) s D X i * centeredPower (z k) s E Y i)| ≤ e) :
    |avg t (fun i => ((X i : ℝ) - avg s (fun n => (D n : ℝ))) *
      ((Y i : ℝ) - avg s (fun n => (E n : ℝ))))| ≤ (∑ i, |c i|)^2 * e := by
  let F := fun j k i => centeredPower (z j) s D X i * centeredPower (z k) s E Y i
  have eq : avg t (fun i => ((X i : ℝ) - avg s (fun n => (D n : ℝ))) *
      ((Y i : ℝ) - avg s (fun n => (E n : ℝ)))) =
      avg t (fun i => ∑ j, c j * ∑ k, c k * F j k i) := by
    apply av_congr; intro i hi
    rw [centered z c hc D s hd _ (hx i hi), centered z c hc E s he _ (hy i hi), sum_mul]
    apply sum_congr rfl; intro j _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl; intro k _
    unfold F centeredPower; ring
  rw [eq, av_linear t c (fun j i => ∑ k, c k * F j k i), sq, mul_assoc]
  apply linear_bound; intro j
  rw [av_linear t c (F j)]
  exact linear_bound c _ e (h j)

end PrimeLambert
