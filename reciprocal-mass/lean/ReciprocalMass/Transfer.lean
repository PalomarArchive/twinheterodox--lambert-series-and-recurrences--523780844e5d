module

public import ReciprocalMass.Error

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve.Table
open Finset Real
open scoped Classical

variable {D : Table} {S : Finset ℕ} {M L p : ℕ} {f : Weight} {y B : ℝ}

def factor (D : Table) (S : Finset ℕ) :=
  ∏ p ∈ S, (1+4*(D.hits p).card/(D.m p:ℝ))

theorem factor_one (D : Table) (S : Finset ℕ) : 1 ≤ D.factor S := by
  apply one_le_prod₀
  intro p _
  exact le_add_of_nonneg_right (by positivity)

def limit (R M : ℕ) (B C : ℝ) (k : ℕ) := (R:ℝ)/M * C * (1/2)^k + B^k

def cost (S : Finset ℕ) (y : ℝ) := 1+2*(S.card:ℝ)*y

theorem cost_ge (S : Finset ℕ) (hy : 0 ≤ y) : 1 ≤ cost S y :=
  le_add_of_nonneg_right (by positivity)

theorem limit_step (R M k : ℕ) (hp : p ∉ S) (hy : 0 ≤ y)
    (hb : ((D.hits p).card:ℝ) ≤ y) :
    limit R M (cost S y) (D.factor S) (k+1) +
      (D.hits p).card * (2*limit R (M*D.m p) (cost S y) (D.factor S) k) ≤
      limit R M (cost (insert p S) y) (D.factor (insert p S)) (k+1) := by
  have h₀ := zero_le_one.trans (cost_ge S hy)
  have h₁ : cost S y + 2*((D.hits p).card:ℝ) ≤ cost (insert p S) y := by
    rw [cost,cost,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
    linarith
  have h₂ := (le_add_of_nonneg_right (by positivity)).trans h₁
  have ht := mul_le_mul (pow_le_pow_left₀ h₀ h₂ k) h₁ (by positivity)
    (by have := h₀.trans h₂; positivity)
  have he : D.factor (insert p S) =
      (1+4*((D.hits p).card:ℝ)/D.m p)*D.factor S := prod_insert hp
  simp only [limit,he,Nat.cast_mul,pow_succ,div_eq_mul_inv,mul_inv_rev]
  linarith only [ht]

/-- At most k successive exceptional coordinates are treated by the discrepancy bound.
All remaining mass is bounded using the number of residues in each exceptional set. -/
theorem transfer (R a k : ℕ) (hl : 0 < L) (hy : 0 ≤ y)
    (hs : D.legal S L y) (hm : 0 < M) (hc : M.Coprime (D.period S))
    (hf : Unit f) (ho : D.observes S f) :
    |err L R M a f| ≤ limit R M (cost S y) (D.factor S) k := by
  induction S using Finset.induction_on generalizing a k M f with
  | empty =>
    have he : f = fun _ => f 0 := funext fun n => ho n 0 (by simp)
    have h₀ := err_constant a R hm hl (hf 0)
    rw [← he] at h₀
    refine h₀.trans ((one_le_pow₀ (cost_ge ∅ hy)).trans (le_add_of_nonneg_left ?_))
    have := factor_one D ∅
    positivity
  | @insert p S hp ih =>
    cases k with
    | zero =>
      simp only [limit,pow_zero,mul_one]
      exact (err_trivial a R hm hl hf).trans (add_le_add_left
        (le_mul_of_one_le_right (by positivity) (factor_one ..)) _)
    | succ k =>
      have hcp := hs.coprime hp
      rw [period,prod_insert hp,Nat.coprime_mul_iff_right] at hc
      obtain ⟨hm₁,hm₂⟩ := hc
      obtain ⟨hx,hx',_,hsub⟩ := hs.2.2 p (mem_insert_self ..)
      have hb : ((D.hits p).card:ℝ) ≤ y := by
        refine le_trans ?_ hx'
        exact_mod_cast (card_le_card hsub).trans (card_range _).le
      have h' (a k r N : ℕ) (hn : 0 < N) (hnc : N.Coprime (D.period S)) :=
        ih a k hs.restrict hn hnc
          (fixedAt_unit (hc := hcp) hf r) (fixedAt_observes ho r)
      rw [err_step ho hs hl hcp hm₁]
      refine (abs_add_le ..).trans (le_trans (add_le_add (h' a (k+1) 0 M hm hm₂) ?_)
        (limit_step R M k hp hy hb))
      refine (abs_sum_le_sum_abs ..).trans ?_
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro r _
      have ha' (s : ℕ) := h' (Nat.chineseRemainder hm₁ a r).val k s (M*D.m p)
        (Nat.mul_pos hm hx) (Nat.coprime_mul_iff_left.mpr ⟨hm₂,hcp⟩)
      rw [two_mul]
      exact (abs_sub ..).trans (add_le_add (ha' r) (ha' 0))

end ReciprocalMass.Sieve.Table
