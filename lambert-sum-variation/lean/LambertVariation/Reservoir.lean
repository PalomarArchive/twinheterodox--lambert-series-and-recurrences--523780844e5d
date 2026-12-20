module

public import LambertVariation.Force

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve Filter
open scoped Classical BigOperators

variable {k R M P w Q : ℕ} {t V η : ℝ}

theorem above (ht : 1 ≤ t) (hx : exp (-257*t) ≤ (V:ℝ))
    (hη : 0 < η) (h₀ : 1 ≤ η*exp t) (hr : exp (speed k*t) ≤ (R:ℝ)) :
    (1/V)^k ≤ (R:ℝ)*η := by
  have ht' : 0 ≤ t := by linarith
  have hp : 0 < V := (exp_pos _).trans_le hx
  have he : (1/V)^k * exp t ≤ exp (speed k*t) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (exp_pos _) hx) k) (exp_pos _).le).trans ?_
    rw [neg_mul,exp_neg,one_div,inv_inv,← exp_nat_mul,← exp_add,exp_le_exp,speed]
    nlinarith only [ht',mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) ht',
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (count k)) ht']
  exact le_trans (le_mul_of_one_le_right (by positivity) h₀)
    ((le_of_eq (by ring : (1/V)^k*(η*exp t)=(1/V)^k*exp t*η)).trans
      (mul_le_mul_of_nonneg_right (he.trans hr) hη.le))

namespace Pattern
variable (A : Pattern k)

theorem u_le (j : Fin k) : A.u j ≤ A.ceiling :=
  single_le_sum (f:=A.u) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem clear_large (h : A.ceiling ≤ w) (p : ℕ) (hp : w < p) (hn : ¬p ∣ M) :
    A.Clear M p := by
  refine ⟨hn,?_⟩
  intro j i hij hd
  have he := Nat.modEq_iff_dvd.mpr hd
  have hi := (A.u_le i).trans_lt (h.trans_lt hp)
  have hj := (A.u_le j).trans_lt (h.trans_lt hp)
  rw [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at he
  exact hij (A.inj he)

theorem sufficient (hrem : Removal) :
    ∃ w R₀ : ℕ, 0 < w ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {R P M : ℕ} {V t : ℝ}, 1 ≤ t → R₀ ≤ R → exp (speed k*t) ≤ (R:ℝ) →
    3^Fintype.card (Vertex k) ≤ η/2*exp t → exp t ≤ V →
    exp (5000*t) ≤ (P:ℝ) → (P:ℝ) ≤ 4*(reservoir P V).card*(10*speed k*t) →
    w.factorial ∣ M → M*(A.ceiling*R) ≤ P → A.witness R M P V := by
  obtain ⟨δ,hδ,N,hd⟩ := A.force hrem
  let E := min 1 (δ/2)
  have he : 0 < E := lt_min zero_lt_one (by positivity)
  obtain ⟨w,hw⟩ := exists_nat_gt (2*coeff (count k)/E+A.ceiling+1)
  have hc := coeff_pos (count k)
  have hw0 : 0 < w := by exact_mod_cast (show (0:ℝ) < w from lt_trans (by positivity) hw)
  have hu : A.ceiling ≤ w := by
    exact_mod_cast (by linarith [show 0 ≤ 2*coeff (count k)/E by positivity] :
      (A.ceiling:ℝ) ≤ w)
  have hb : 2*coeff (count k)/E ≤ w := by linarith [Nat.cast_nonneg (α:=ℝ) A.ceiling]
  refine ⟨w,N,hw0,δ,hδ,?_⟩
  intro R P M V t ht hn hr ha hv hp hv' hm hc'
  let S := (primes t).filter fun p => ¬p ∣ M
  let T := (primes t).filter fun p => p ∣ M
  have hs : Legal plain S 1 t := (legal t).sub (filter_subset ..)
  have hT : Legal plain T 1 t := (legal t).sub (filter_subset ..)
  have hw' (p) (hh : p ∈ S) : w < p := lt_of_not_ge fun h =>
    (mem_filter.mp hh).2 ((Nat.dvd_factorial (hs.fit.primes p hh).pos h).trans hm)
  have he' : 2*coeff (count k)*debt S ≤ E := by
    refine (mul_le_mul_of_nonneg_left (debt_small hw0 hw') (by positivity :
      0 ≤ 2*coeff (count k))).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀ he).mp hb).trans_eq (mul_comm _ _)
  obtain ⟨H,hx,hx'⟩ := majorant hs ht (he'.trans (min_le_left ..))
  have ht0 : 0 < P := by exact_mod_cast (exp_pos _).trans_le hp
  have hr0 : 0 < R := by exact_mod_cast (exp_pos _).trans_le hr
  have hhigh (p : ℕ) (hh : p ∈ primes t) : (p:ℝ) ≤ V :=
    (log_le_iff_le_exp (by exact_mod_cast (Nat.prime_of_mem_primesLE hh).pos :
      (0:ℝ)<p)).mp ((legal t).size p hh) |>.trans hv
  have hsmall : vol plain T * H.x * t ≤ 2 := by
    have hg : vol plain T*vol plain S = vol plain (primes t) := by
      rw [vol,vol,← prod_union (show Disjoint T S from disjoint_left.mpr fun _ ht hs =>
        (mem_filter.mp hs).2 (mem_filter.mp ht).2)]
      rw [show T ∪ S = primes t from filter_union_filter_not_eq ..];rfl
    have hy := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx' hT.fit.vol_pos.le) (show 0 ≤ t by linarith)
    rw [mul_left_comm _ 2,hg] at hy; linarith [reciprocal t]
  obtain ⟨c,hc₀,z,hz,hpop⟩ := A.popular hr0 ht0 hc'
    (fun p hh => ⟨(mem_filter.mp hh).2,hT.fit.primes p hh,hhigh p (mem_filter.mp hh).1⟩)
    (quota_check k ht hT hp H.pos hsmall hv')
  have ha' : 1 ≤ δ*exp t := by
    have ht' := one_le_pow₀ (n:=Fintype.card (Vertex k)) (by norm_num : (1:ℝ) ≤ 3)
    linarith
  have hcl (p) (hh : p ∈ S) := A.clear_large hu p (hw' p hh) (mem_filter.mp hh).2
  refine hd R hn hr0 M P V c z H.x _ (mem_filter.mp hc₀).1 hz H.pos
    (above ht hx hδ ha' hr) hpop (A.ignores c M z _)
    (A.uniform c M z ht hδ ha hr H hx (he'.trans (min_le_right ..)) hs.fit hcl) ?_
  intro i y
  unfold onRows normed
  apply div_le_div_of_nonneg_right _ H.pos.le
  refine le_trans ?_ (H.major _)
  refine mark_le ?_
  intro hq p hps
  rw [plain,mem_singleton,← Nat.dvd_iff_mod_eq_zero]
  intro hf
  have hq' := Nat.prime_of_mem_primesLE (mem_filter.mp hq).1
  have hh := hhigh p (mem_filter.mp hps).1
  rw [(Nat.prime_dvd_prime_iff_eq (hs.fit.primes p hps) hq').mp hf] at hh
  exact (mem_filter.mp hq).2.not_ge hh

end Pattern
end LambertVariation.Mesh
