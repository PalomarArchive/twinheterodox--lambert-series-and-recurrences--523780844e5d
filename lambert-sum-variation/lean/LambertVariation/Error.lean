module

public import LambertVariation.Rect
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {R K L : ℕ} {f g : Test I}

omit [Fintype I] in
theorem prod_error (s : Finset I) {v : I → ℝ} {a : ℝ} (ha : 1 ≤ a)
    (h : ∀ i, |v i-a| ≤ 1) :
    |∏ i ∈ s, v i - a^s.card| * a ≤ 3^s.card*a^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha' : 0 < a := by linarith
    have hv : |v i| ≤ 2*a := by
      have := abs_le.mp (h i)
      rw [abs_le]
      constructor <;> linarith
    have hc : (1:ℝ) ≤ 3^s.card := one_le_pow₀ (by norm_num)
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ,pow_succ]
    rw [show v i * ∏ i ∈ s, v i - a^s.card*a =
        v i * ((∏ i ∈ s, v i) - a^s.card)+(v i-a)*a^s.card by ring]
    refine (mul_le_mul_of_nonneg_right (abs_add_le ..) ha'.le).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos ha' _)]
    refine (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ((h i).trans hc) (by positivity))) ha'.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ih ha'.le]

theorem repeat_mean (hK : 0 < K) (hf : repeats K f) (hd : K ∣ L) (hL : 0 < L) :
    mean L f = mean K f := by
  rw [mean_period hK hf,mean_eq]
  simp only [ap_exact _ hK hd,prod_const,card_univ,← sum_mul,div_pow]
  field_simp

def small {I : Type} (f : Test I) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem small.mean_bounds (hf : small f) (hR : 0 < R) :
    0 ≤ mean R f ∧ mean R f ≤ 1 := by
  refine ⟨?_,(mean_mono (g:=1) R (fun x => (hf x).2)).trans_eq (mean_one I hR)⟩
  rw [mean_eq]
  exact div_nonneg (sum_nonneg fun _ _ => (hf _).1) (by positivity)

theorem periodic_error (hK : 0 < K) (hf : repeats K f) (hu : small f) (hR : 0 < R) :
    |mean R f - mean K f| * R ≤ 3^Fintype.card I * K := by
  let d := Fintype.card I
  have hr : (0:ℝ) < R := by positivity
  have hk : (0:ℝ) < K := by positivity
  rcases le_total R K with h|h
  · have h1 := hu.mean_bounds hR
    have h2 := hu.mean_bounds hK
    exact mul_le_mul ((abs_le.mpr (by constructor <;> linarith) : |mean R f - mean K f| ≤ 1).trans
      (one_le_pow₀ (by norm_num))) (by exact_mod_cast h) hr.le (by positivity)
  let a := (R:ℝ)/K
  have ha : 1 ≤ a := (one_le_div hk).mpr (by exact_mod_cast h)
  have ha' : 0 < a := by linarith
  have hb : a*K = R := div_mul_cancel₀ _ hk.ne'
  have hi (u : I → Fin K) :
      |f (point u)*(∏ i, test R K (point u i) 1) - f (point u)*a^d| * a ≤ 3^d*a^d := by
    rw [← mul_sub,abs_mul,mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) ((abs_of_nonneg (hu _).1).trans_le (hu _).2 :
      |f (point u)| ≤ 1)).trans ?_
    simpa only [card_univ] using prod_error univ ha (v:=fun i => test R K (point u i) 1)
      (fun i => by have := ap_bounds R (point u i) hK; rw [abs_le]; unfold a; constructor <;> linarith)
  have he : mean K f = (∑ u : I → Fin K, f (point u)*a^d)/(R:ℝ)^d := by
    rw [mean_eq,← sum_mul,← hb,mul_pow]
    unfold d
    field_simp
  rw [he,mean_period hK hf,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (pow_pos hr _)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hr _)]
  have hs := sum_le_sum (s:=univ) (fun u _ => hi u)
  rw [← sum_mul,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow] at hs
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hs hk.le).trans_eq ?_)
  · rw [mul_assoc _ a, hb]
    exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) hr.le
  · rw [← hb,mul_pow]
    unfold d
    ring

end LambertVariation.Mesh
