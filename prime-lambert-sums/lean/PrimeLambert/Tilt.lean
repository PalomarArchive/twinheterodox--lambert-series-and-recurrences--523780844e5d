module

public import PrimeLambert.Model

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset


theorem av_add (s : Finset ℕ) (v z : ℕ → ℝ) :
    avg s (fun i => v i + z i) = avg s v + avg s z := by
  rw [avg, avg, avg, sum_add_distrib, mul_add]

theorem tilt_one (t : Finset ℕ) (ht : t.Nonempty) (f : ℕ → ℝ)
    (hs : SymmetricLaw t f) (hb : ∀ i ∈ t, |f i| ≤ 1/2) (a : ℝ) (ha : |a| = 2) :
    avg t (fun i => exp (a * f i)) ≤ exp (4 * moment t f 2) := by
  have h : avg t f = 0 := by
    have h' := hs (fun x => x)
    simp only [avg, sum_neg_distrib, mul_neg] at h' ⊢
    linarith
  calc
    _ ≤ avg t (fun i => 4 * f i ^ 2 + 1 + a * f i) := by
      refine av_le fun i hi => ?_
      have h₁ : |a * f i| ≤ 1 := by rw [abs_mul, ha]; linarith [hb i hi]
      have h₂ := (abs_le.mp (abs_exp_sub_one_sub_id_le h₁)).2
      have h₃ : a^2 = 4 := by rw [← sq_abs, ha]; norm_num
      rw [mul_pow, h₃] at h₂; linarith
    _ = 4 * moment t f 2 + 1 := by
      rw [av_add, av_add, av_const ht, av_mul, av_mul, h, mul_zero, add_zero]; rfl
    _ ≤ _ := add_one_le_exp _

theorem tilt (t P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (ht : t.Nonempty)
    (hind : Independent t P Z) (hsym : ∀ p ∈ P, SymmetricLaw t (Z p))
    (hb : ∀ p ∈ P, ∀ i ∈ t, |Z p i| ≤ 1/2) (a : ℝ) (ha : |a| = 2) :
    avg t (fun i => exp (a * total P Z i)) ≤ exp (4 * ∑ p ∈ P, moment t (Z p) 2) := by
  induction P using Finset.induction_on with
  | empty => simp [total, av_const ht]
  | @insert p r hp ih =>
    have hr := subset_insert p r
    have hin : Independent t r Z := fun q hq s hs => hind q (hr hq) s (hs.trans hr)
    have ih' := ih hin (fun q hq => hsym q (hr hq)) (fun q hq => hb q (hr hq))
    have he : ∀ i, exp (a * total (insert p r) Z i) =
        exp (a * Z p i) * exp (a * total r Z i) := by
      intro i; simp only [total, sum_insert hp, mul_add, exp_add]
    rw [funext he, hind p (mem_insert_self ..) r hr hp (fun x => exp (a*x)) (fun x => exp (a*x)),
      sum_insert hp, mul_add, exp_add]
    exact mul_le_mul (tilt_one t ht _ (hsym p (mem_insert_self ..)) (hb p (mem_insert_self ..)) a ha)
      ih' (by unfold avg; positivity) (exp_pos _).le

theorem top_moment (t P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (ht : t.Nonempty)
    (hind : Independent t P Z) (hsym : ∀ p ∈ P, SymmetricLaw t (Z p))
    (hb : ∀ p ∈ P, ∀ i ∈ t, |Z p i| ≤ 1/2) (m : ℕ)
    (hv : 32 * exp (4 * ∑ p ∈ P, moment t (Z p) 2) ≤ 2^m) :
    (m.factorial : ℝ)⁻¹ * moment t (total P Z) m ≤ 1/16 := by
  let f := total P Z
  have he : ∀ x : ℝ, 2^m * ((m.factorial : ℝ)⁻¹ * x^m) ≤ exp (2*x) + exp (-2*x) := by
    intro x
    rw [mul_left_comm, ← mul_pow, ← div_eq_inv_mul]
    calc
      _ ≤ |2*x|^m / (m.factorial : ℝ) := by
        rw [← abs_pow]; exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ exp |2*x| := pow_div_factorial_le_exp _ (abs_nonneg _) m
      _ ≤ _ := by
        rw [neg_mul]
        rcases le_total 0 (2*x) with h|h
        · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
        · rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (exp_pos _).le
  have h := av_le (s := t) (f := fun i => 2^m * ((m.factorial : ℝ)⁻¹ * f i^m))
    (g := fun i => exp (2*f i) + exp (-2*f i)) (fun i _ => he (f i))
  rw [av_mul, av_mul, av_add] at h
  have h₂ := h.trans (add_le_add (tilt t P Z ht hind hsym hb 2 (by norm_num))
    (tilt t P Z ht hind hsym hb (-2) (by norm_num)))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^m by positivity)
  change 2^m * ((m.factorial : ℝ)⁻¹ * avg t (fun i => f i ^ m)) ≤ _
  linarith

end PrimeLambert
