module

public import LambertVariation.Ticket

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

variable {S : Finset ℕ} {m k : ℕ} {t x : ℝ}

theorem trunc_relative {L : List ℕ} (hl : L.Nodup) (h : Fit plain L.toFinset)
    (hk : 16*mass plain L.toFinset ≤ k) :
    |trunc L k density-vol plain L.toFinset| ≤ exp (-(k:ℝ)/4)*vol plain L.toFinset := by
  refine (trunc_bound hl h k).trans ?_
  have half : (1/2:ℝ) ≤ exp (-1/2) := by
    rw [show (-1:ℝ)/2= -(1/2) by ring,exp_neg,le_inv_comm₀ (by norm_num) (by positivity)]
    have := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  refine (mul_le_mul (bulk_le plain L.toFinset) (pow_le_pow_left₀ (by norm_num) half k)
    (by positivity) (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.floor (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith

theorem normalize {r : ℕ} (hr : r ≤ m) (hs : mass plain S ≤ 16)
    (hx : 1 ≤ 2*exp 32*x) :
    envelope m S * (2^m*debt S) ≤ coeff m * debt S * x^r := by
  have hp : 0 < x := pos_of_mul_pos_right (by linarith : 0 < 2*exp 32*x) (by positivity)
  have h1 : 1 ≤ (2*exp 32)^m*x^r := by
    have h2 : 1 ≤ (2*exp 32*x)^r := one_le_pow₀ hx
    rw [mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by linarith [add_one_le_exp 32]) hr) (by positivity))
  have h3 : envelope m S ≤ exp (load m*16) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (by unfold load;positivity))
  have h4 := debt_nn S
  refine (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (2:ℝ)^m*debt S)).trans ?_
  refine (le_mul_of_one_le_right (by positivity) h1).trans_eq ?_
  unfold coeff
  ring

theorem slice (h : Legal plain S 1 t) (ht : log 2 ≤ t)
    (hs : ∀ p ∈ S, t/4 < log p) (hk : 0 < k) (m : ℕ) :
    Nonempty (Ticket m S (exp (1536*k*t)) (exp (-16*k)) (coeff m*debt S)) := by
  have ha : mass plain S ≤ 16 := by
    simp only [mass,plain_rate,density]
    exact prime_band (by linarith [log_two_lower] : 0 < t)
      (fun p hp => ⟨h.fit.primes p hp,hs p hp,h.size p hp⟩)
  let r := 512*k
  let L := S.toList
  have he : L.toFinset = S := toList_toFinset S
  have hl : L.Nodup := nodup_toList S
  have hf : Fit plain L.toFinset := he.symm ▸ h.fit
  let x := trunc L r density
  have hb : |x-vol plain S| ≤ exp (-16*k)*vol plain S := by
    have hh := trunc_relative (k:=r) hl hf (by
      rw [he];unfold r;push_cast;linarith [show (1:ℝ) ≤ k by exact_mod_cast hk])
    rw [he] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) h.fit.vol_pos.le)
    unfold r; push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hx : 1 ≤ 2*exp 32*x := by
    have hh : exp (-16*k) ≤ 1/2 := (exp_le_exp.mpr
      (by linarith [Nat.cast_nonneg (α:=ℝ) k] : -16*(k:ℝ) ≤ -8*k)).trans
        ((exp_small hk).trans (by norm_num))
    have hv : exp (-32) ≤ vol plain S :=
      (exp_le_exp.mpr (by linarith : (-32:ℝ) ≤ -2*mass plain S)).trans h.fit.floor
    have hy : exp (-32) ≤ 2*x := by
      linarith [(abs_le.mp hb).1,mul_le_mul_of_nonneg_right hh h.fit.vol_pos.le]
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)] at hy
    linarith
  have hp := pos_of_mul_pos_right (by linarith : 0 < 2*exp 32*x) (by positivity)
  refine ⟨⟨fun n => trunc L r (fun p => event p n),x,hp,?_,hb,?_,?_⟩⟩
  · intro n
    have hh := (majorizes hl hf r n).1 (Even.mul_right (by decide : Even 512) k)
    rwa [he] at hh
  · intro I J inst f s hc i hi
    apply (pay hl r (hits f i) (fun p hq => hc.pay hi (by rwa [he] at hq))).raise
    rw [he]
    have hnn : 0 ≤ price S := add_nonneg zero_le_one (sum_nonneg fun _ _ => by positivity)
    refine (pow_le_pow_left₀ hnn (price_bound h ht) r).trans_eq ?_
    rw [← exp_nat_mul]
    unfold r;push_cast;congr 1;ring
  · intro I J inst f s hc hm
    have hh := discrepancy hl (show Channel (hits f) s L.toFinset by rwa [he]) hm (fun _ => r)
    rw [observed,predicted,prod_const,he] at hh
    exact hh.trans (normalize hm ha hx)

end LambertVariation.Mesh
