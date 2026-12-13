module

public import PrimeClasses.Bounds

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def height (I : Finset (ι → ℕ)) := I.sup deg

def bound (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (a : ι → ℕ) :=
  mass I z * ((deg a:ℝ)+2)^height I

theorem bound_nn (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (a : ι → ℕ) : 0 ≤ bound I z a :=
  mul_nonneg (mass_nn _ _) (by positivity)

variable {I : Finset (ι → ℕ)} {z : (ι → ℕ) → ℤ} {w a x : ι → ℕ} {T : ℕ}

theorem leading_bound (h : Tuned w a x T) (ht : 1 ≤ T)
    {F : Finset (ι → ℕ)} (hf : F ⊆ I) {d : ℕ}
    (hd : ∀ j ∈ F, z j ≠ 0 → (∀ i, w i = 0 → j i ≤ a i) → wt w j ≤ d) :
    |(form F z x:ℝ)| ≤ bound I z a * (T:ℝ)^d := by
  have hm : mass F z ≤ mass I z :=
    sum_le_sum_of_subset_of_nonneg hf fun _ _ _ => abs_nonneg _
  rw [bound,mul_assoc]
  refine le_trans (basic _ _ _ _ ?_) (mul_le_mul_of_nonneg_right hm (by positivity))
  intro j hj hz
  by_cases he : ∀ i, w i = 0 → j i ≤ a i
  · refine (h.major j).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (deg a)]) (le_sup (f:=deg) (hf hj))
    exact pow_le_pow_right₀ (by exact_mod_cast ht) (hd j hj hz he)
  push Not at he
  obtain ⟨i,hi,hj'⟩ := he
  have hzero : ways j x = 0 :=
    prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt (by rwa [h.fixed i hi]))
  rw [hzero,Nat.cast_zero]
  positivity

theorem dominant (lead : Lead I z w a) (h : Tuned w a x T)
    (ht : 1 ≤ T) (ht' : 2*deg a ≤ T) (hB : 2 * slack a * bound I z a ≤ T) :
    (T:ℝ)^wt w a ≤ 2 * slack a * |(form I z x:ℝ)| ∧
    |(form I z x:ℝ)| ≤ bound I z a * (T:ℝ)^wt w a := by
  refine ⟨?_,leading_bound h ht (Subset.refl I) (fun j hj hz _ => lead.top j hj hz)⟩
  have hd := lead.pos
  have he : ∀ j ∈ I.erase a, z j ≠ 0 → (∀ i, w i = 0 → j i ≤ a i) → wt w j ≤ wt w a-1 := by
    intro j hj hz hi
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    have := lead.top j hj' hz
    have hn := fun heq => hne (lead.unique j hj' hz heq hi)
    exact Nat.le_sub_one_of_lt (lt_of_le_of_ne this hn)
  have hs := slack_one a
  have herr : 2 * slack a * |(form (I.erase a) z x:ℝ)| ≤ (T:ℝ)^wt w a := by
    refine (mul_le_mul_of_nonneg_left (leading_bound h ht (erase_subset a I) he) (by linarith)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (T:ℝ)^(wt w a-1))).trans_eq ?_
    rw [← pow_succ',Nat.sub_add_cancel hd]
  have ha : (ways a x:ℝ) ≤ |(form I z x:ℝ)| + |(form (I.erase a) z x:ℝ)| := by
    have h₁ : (1:ℝ) ≤ |(z a:ℝ)| := by exact_mod_cast Int.one_le_abs lead.nz
    have hv : form I z x - form (I.erase a) z x = z a * (ways a x:ℤ) := by
      unfold form
      exact sub_eq_of_eq_add (add_sum_erase _ _ lead.mem).symm
    have hh := abs_sub (form I z x:ℝ) (form (I.erase a) z x:ℝ)
    rw [← Int.cast_sub,hv,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast] at hh
    exact (le_mul_of_one_le_left (by positivity) h₁).trans hh
  linarith [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ slack a),h.minor ht']

end PrimeClasses
