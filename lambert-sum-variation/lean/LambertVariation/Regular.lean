module

public import LambertVariation.Removal

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

def speed (k : ℕ) := 10000*((count k:ℝ)+k+1)
theorem fast (k : ℕ) : 10000 ≤ speed k := by
  unfold speed
  linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) (count k)]

variable {k m R : ℕ} {S : Finset ℕ} {B ε E t η : ℝ}

def normed (w : Weight) (x : ℝ) : Weight := fun n => w n/x

theorem mean_div {I : Type} [Fintype I] (f : Test I) (x : ℝ) (R : ℕ) :
    mean R (fun a => f a/x) = mean R f/x := (expect_div ..).symm

theorem transport {I J : Type} [Fintype I] {s : Finset J} {f : J → (I → ℕ) → ℕ}
    (H : Ticket m S B ε E) (hc : Channel (hits f) s S) (hm : s.card ≤ m)
    (hr : 0 < R) (he : E ≤ η/2)
    (hx : 3^Fintype.card I * B^s.card ≤ (η/2*H.x^s.card)*R) :
    |mean R (joint (normed H.w H.x) f s) - 1| ≤ η := by
  have h := (Charge.prod (H.charge hc)).error (modulus_pos hc.fit) hr
  have hh := (mul_le_mul_iff_left₀ (by positivity : 0 < (R:ℝ))).mp (h.trans hx)
  have hp : 0 < H.x^s.card := pow_pos H.pos _
  have he' := (H.estimate hc hm).trans (mul_le_mul_of_nonneg_right he hp.le)
  have hu : joint (normed H.w H.x) f s =
      fun a => joint H.w f s a / H.x^s.card := by
    ext a
    simp only [joint,eval_prod,normed,prod_div_distrib,prod_const]
  rw [hu,mean_div,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (abs_sub_le _ (mean (modulus S) (joint H.w f s)) _).trans
    (by unfold joint at *; linarith only [hh,he'])

theorem budget (ht : 1 ≤ t) (hη : 0 < η) (ha : 3^Fintype.card (Vertex k) ≤ η/2*exp t)
    (hr : exp (speed k*t) ≤ (R:ℝ)) {x : ℝ} (hx : exp (-257*t) ≤ x) {a : ℕ}
    (hn : a ≤ count k) :
    3^Fintype.card (Vertex k) * exp (4096*t)^a ≤ (η/2*x^a)*(R:ℝ) := by
  have ht0 : 0 ≤ t := by linarith
  have hi : (a:ℝ) ≤ count k := by exact_mod_cast hn
  have he : exp t * exp (4096*t)^a ≤ exp (-257*t)^a * exp (speed k*t) := by
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp,speed]
    nlinarith only [ht0, mul_le_mul_of_nonneg_right hi ht0,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) ht0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) ht0]
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ exp (4096*t)^a)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul
    (pow_le_pow_left₀ (exp_pos _).le hx _) (by exact_mod_cast hr)
    (exp_pos _).le (pow_nonneg ((exp_pos _).le.trans hx) _))) (by positivity)

theorem Pattern.uniform (A : Pattern k) (c M z : ℕ) (ht : 1 ≤ t) (hη : 0 < η)
    (ha : 3^Fintype.card (Vertex k) ≤ η/2*exp t) (hr : exp (speed k*t) ≤ (R:ℝ))
    (H : Ticket (count k) S (exp (4096*t)) ε E)
    (hx : exp (-257*t) ≤ H.x) (he : E ≤ η/2) (hs : Fit plain S)
    (hc : ∀ p ∈ S, A.Clear M p) :
    Uniform (A.onRows c M z (normed H.w H.x)) R η := by
  intro s h
  have hn : s.card ≤ count k := card_le_card h
  have hr' : 0 < R := by exact_mod_cast (exp_pos _).trans_le hr
  simp_rw [A.lifts]
  exact transport H (A.channel c M z h hs hc) hn hr' he
    (budget (R:=R) ht hη ha hr hx hn)

end LambertVariation.Mesh
