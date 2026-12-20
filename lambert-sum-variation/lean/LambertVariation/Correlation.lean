module

public import LambertVariation.Split

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

variable {I J : Type} [Fintype I] {S : Finset ℕ} {s t : Finset J}
  {u : J → ℕ → Test I} {p m : ℕ} {L : List ℕ}

def load (m : ℕ) := 2^m+2*(m:ℝ)
def envelope (m : ℕ) (S : Finset ℕ) := exp (load m * mass plain S)
def debt (S : Finset ℕ) := ∑ p ∈ S, density p ^ 2

theorem debt_nn (S : Finset ℕ) : 0 ≤ debt S := sum_nonneg fun _ _ => sq_nonneg _
theorem mass_nn (S : Finset ℕ) : 0 ≤ mass plain S := sum_nonneg fun _ _ => rate_nn _ _
theorem load_ineq (hm : s.card ≤ m) : (2:ℝ)^s.card ≤ load m :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm).trans (le_add_of_nonneg_right (by positivity))

theorem pred_le (hl : L.Nodup) (h : Fit plain L.toFinset) (hm : s.card ≤ m) (k : J → ℕ) :
    |predicted s L k| ≤ envelope m L.toFinset := by
  have he (i : J) : |trunc L (k i) density| ≤ exp (2*mass plain L.toFinset) := by
    induction L with
    | nil => simp [trunc,mass]
    | cons p L ih =>
      rw [List.nodup_cons] at hl
      rw [List.toFinset_cons] at h ⊢
      have hp : p ∉ L.toFinset := by simpa using hl.1
      have h' := h.sub (subset_insert p _)
      have hx := ih hl.2 h'
      rw [mass,sum_insert hp,plain_rate,mul_add,exp_add]
      generalize hk : k i = n at *
      cases n with
      | zero =>
        rw [trunc_zero,abs_one]
        exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr
          (by unfold density;positivity)) (by rwa [trunc_zero,abs_one] at hx)
      | succ n =>
        rw [trunc]
        refine (abs_sub ..).trans ?_
        rw [abs_mul,abs_of_nonneg (show 0 ≤ density p by unfold density; positivity)]
        have hv : |trunc L n density| ≤ 2*exp (2*mass plain L.toFinset) := by
          have h2 := (trunc_bound hl.2 h' n).trans (mul_le_mul (bulk_le plain L.toFinset)
            (pow_le_one₀ (by norm_num) (by norm_num) : (1/2:ℝ)^n ≤ 1) (by positivity) (by positivity))
          have h3 : 1 ≤ exp (2*mass plain L.toFinset) :=
            one_le_exp_iff.mpr (mul_nonneg (by norm_num) (mass_nn _))
          rw [abs_le] at h2 ⊢
          constructor <;> linarith [h'.vol_pos,h'.vol_le]
        refine (add_le_add hx (mul_le_mul_of_nonneg_left hv
          (show 0 ≤ density p by unfold density; positivity))).trans ?_
        exact le_trans (le_of_eq (by ring : exp (2*mass plain L.toFinset) +
          density p*(2*exp (2*mass plain L.toFinset)) =
            (2*density p+1)*exp (2*mass plain L.toFinset)))
          (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le)
  rw [predicted,abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => he i)).trans ?_
  rw [prod_const,← exp_nat_mul,envelope,exp_le_exp,← mul_assoc]
  have h1 : (s.card:ℝ) ≤ m := by exact_mod_cast hm
  apply mul_le_mul_of_nonneg_right _ (mass_nn _)
  unfold load
  linarith [show (0:ℝ) ≤ 2^m by positivity]

theorem account {a b r r' E D x y : ℝ} (_hE : 0 ≤ E) (_hD : 0 ≤ D)
    (ha : |a| ≤ x) (hb : |a-b| ≤ y) (hr : |r'| ≤ E) (he : |r-r'| ≤ E*D) :
    |a*r-b*r'| ≤ x*(E*D)+y*E := by
  rw [show a*r-b*r'=a*(r-r')+(a-b)*r' by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha he (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb hr (abs_nonneg _) ((abs_nonneg _).trans hb))

theorem absorb (hp : p ∉ S) (hm : s.card ≤ m) :
    (∑ t ∈ s.powerset, ((mark (t=∅)+density p) *
      (envelope m S*(2^m*debt S))+density p^2*envelope m S)) ≤
      envelope m (insert p S)*(2^m*debt (insert p S)) := by
  have hn : 0 ≤ density p := by unfold density;positivity
  have he : 0 < envelope m S := exp_pos _
  have ha : (∑ t ∈ s.powerset, mark (t=∅)) = 1 := by
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)) (fun _ _ hn => mark_no hn)]
    exact mark_yes rfl
  have hd : debt (insert p S) = density p^2 + debt S := sum_insert hp
  have hv : envelope m (insert p S) = exp (load m*density p)*envelope m S := by
    rw [envelope,mass,sum_insert hp,plain_rate,mul_add,exp_add]
    rfl
  have hc : (2:ℝ)^s.card ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
  have hu : 1+(2:ℝ)^s.card*density p ≤ exp (load m*density p) :=
    (show 1+(2:ℝ)^s.card*density p ≤ load m*density p+1 by
      linarith only [mul_le_mul_of_nonneg_right (load_ineq hm) hn]).trans (add_one_le_exp _)
  have h1 : 1 ≤ exp (load m*density p) := (le_add_of_nonneg_right (by positivity)).trans hu
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,ha,sum_const,sum_const,card_powerset,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,hv,hd]
  have ht := mul_le_mul_of_nonneg_right hu (mul_nonneg he.le
    (mul_nonneg (by positivity : (0:ℝ) ≤ 2^m) (debt_nn S)))
  have ht' := mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_left (by positivity) h1))
    (mul_nonneg (sq_nonneg (density p)) he.le)
  linarith only [ht,ht']

theorem discrepancy (hl : L.Nodup) (h : Channel u s L.toFinset) (hm : s.card ≤ m)
    (k : J → ℕ) : |observed u s L k - predicted s L k| ≤
      envelope m L.toFinset*(2^m*debt L.toFinset) := by
  induction L generalizing k with
  | nil =>
    have h1 : modulus ∅ = 1 := prod_empty
    have h2 : tensor u s [] k = 1 := prod_eq_one fun _ _ => rfl
    simp only [observed,h2,List.toFinset_nil,h1,mean_one I (by decide : 0 < 1),
      predicted,trunc,prod_const_one,sub_self,abs_zero,debt,sum_empty,mul_zero,le_refl]
  | cons p L ih =>
    rw [observed_step hl h,predicted_step,← sum_sub_distrib,List.toFinset_cons]
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons] at h
    have hd := h.sub (subset_insert p _)
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans
      (absorb (S:=L.toFinset) (p:=p) (by simpa using hl.1) hm))
    intro t ht
    rw [← mul_sub,abs_mul]
    have hp := h.local_error (mem_powerset.mp ht) (mem_insert_self ..)
    exact (mul_le_of_le_one_left (abs_nonneg _) (gate_le ..)).trans
      (account (exp_pos _).le (mul_nonneg (by positivity) (debt_nn _))
        hp.2 hp.1 (pred_le hl.2 hd.fit hm _) (ih hl.2 hd _))

end LambertVariation.Mesh
