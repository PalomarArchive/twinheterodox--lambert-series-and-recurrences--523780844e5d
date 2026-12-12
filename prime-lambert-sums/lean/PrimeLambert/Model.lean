module

public import PrimeLambert.Moments

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset


theorem sine_zero (t : Finset ℕ) (f : ℕ → ℝ) (hf : SymmetricLaw t f) :
    avg t (fun i => sin (f i)) = 0 := by
  have h := hf sin
  simp only [sin_neg, avg, sum_neg_distrib, mul_neg] at h ⊢
  linarith

theorem factor (t P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (ht : t.Nonempty)
    (hind : Independent t P Z) (hsym : ∀ p ∈ P, SymmetricLaw t (Z p)) (u : ℝ) :
    avg t (fun i => cos (u + total P Z i)) =
      (∏ p ∈ P, avg t (fun i => cos (Z p i))) * cos u := by
  induction P using Finset.induction_on with
  | empty => simp [total, av_const ht]
  | @insert p r hp ih =>
    have hr := subset_insert p r
    have hin : Independent t r Z := fun q hq s hs => hind q (hr hq) s (hs.trans hr)
    have ih' := ih hin (fun q hq => hsym q (hr hq))
    have he : ∀ i, cos (u + total (insert p r) Z i) =
        cos (Z p i) * cos (u + total r Z i) - sin (Z p i) * sin (u + total r Z i) := by
      intro i
      simp only [total, sum_insert hp, add_left_comm u (Z p i)]
      exact cos_add _ _
    rw [funext he, av_sub, hind p (mem_insert_self ..) r hr hp cos (fun x => cos (u + x)),
      hind p (mem_insert_self ..) r hr hp sin (fun x => sin (u + x)),
      sine_zero t _ (hsym p (mem_insert_self ..)), zero_mul, sub_zero, ih',
      prod_insert hp, mul_assoc]

theorem small_angle (x : ℝ) (h : |x| ≤ 1) : 0 ≤ cos x ∧ cos x ≤ 1 - (1/4)*x^2 := by
  have h₁ : |x|^2 ≤ 1 := by nlinarith [abs_nonneg x]
  have h₂ : |x|^4 ≤ |x|^2 := by nlinarith [sq_nonneg |x|]
  obtain ⟨a,b⟩ := abs_le.mp (cos_bound h)
  rw [sq_abs] at h₁ h₂
  constructor <;> nlinarith

theorem each_bound (t : Finset ℕ) (f : ℕ → ℝ) (ht : t.Nonempty) (hf : ∀ i ∈ t, |f i| ≤ 1) :
    |avg t (fun i => cos (f i))| ≤ exp (-(1/4) * moment t f 2) := by
  apply (av_abs ..).trans
  calc
    _ ≤ avg t (fun i => 1 - (1/4) * f i ^ 2) := by
      apply av_le; intro i hi
      obtain ⟨a,b⟩ := small_angle _ (hf i hi)
      exact (abs_of_nonneg a).le.trans b
    _ = -(1/4) * moment t f 2 + 1 := by
      rw [av_sub, av_const ht, av_mul, moment]; ring
    _ ≤ _ := add_one_le_exp _

theorem decay (t P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (ht : t.Nonempty)
    (hind : Independent t P Z) (hsym : ∀ p ∈ P, SymmetricLaw t (Z p))
    (hsmall : ∀ p ∈ P, ∀ i ∈ t, |Z p i| ≤ 1) (u : ℝ) :
    |avg t (fun i => cos (u + total P Z i))| ≤
      exp (-(1/4) * ∑ p ∈ P, moment t (Z p) 2) := by
  rw [factor t P Z ht hind hsym, abs_mul, abs_prod, mul_sum, exp_sum]
  have h := prod_le_prod₀ (s := P) (fun p _ => abs_nonneg (avg t (fun i => cos (Z p i))))
    (fun p hp => each_bound t _ ht (hsmall p hp))
  exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one u)).trans h

end PrimeLambert
