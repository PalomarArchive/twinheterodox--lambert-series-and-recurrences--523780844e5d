module

public import LambertVariation.Residue

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real Sieve Walk Filter
open scoped Classical

variable {a N K H Z i k j t n r b : ℕ} {f : ℕ → ℤ} {X y : ℝ}
  {U : Layout a N K H Z} {V : Assignment U.tab Z t}

namespace Frame
variable (J : Frame U V)

theorem track (hr : U.Placed V r) (hi : i ∈ U.tab.rows) (hj : j ∈ Icc 1 K)
    (hs : U.tab.s i j ≤ 2*J.P.R)
    (hl : 3*y ≤ J.cut) (hw : 3*(U.W V:ℝ) ≤ exp J.cut) (hv : 256*√J.τ ≤ y) :
    Track (J.draw r) (U.tab.s i j) (U.known i j) y := by
  have he := J.early hr hi hj
  have hh := U.high
  have hj' : j ∈ Icc 1 H := mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans
    (Nat.le_of_succ_le hh)⟩
  have hp := U.hN
  have hc : J.cut ≤ J.τ := div_le_self (by linarith [J.ht])
    (one_le_pow₀ (by exact_mod_cast Nat.mul_pos hp (show 0 < H by omega)))
  refine ⟨⟨?_,?_⟩,hs,he,?_⟩
  · change 1 ≤ exp (-3*y)*((J.P.R:ℝ)/(U.W V))
    have hw' := U.pos V
    rw [neg_mul,exp_neg,← div_eq_inv_mul,one_le_div (exp_pos _),le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left J.small (exp_pos _).le).trans
      ((le_of_eq (exp_add ..).symm).trans ((exp_le_exp.mpr (by linarith [J.ht])).trans (length_lb _)))
  · exact (exp_le_exp.mpr (show -y ≤ -256*√J.τ by linarith)).trans
      (stratified (J.draw r).legal (J.draw r).ht).1
  intro n hn v hvm hv'
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
  have hd' : p ∣ (J.Y hi).rest r n j := by
    change p ∣ (n+U.tab.s i j)/((r+U.tab.s i j).gcd (U.W V))
    rw [he];exact hd.trans (Nat.mem_divisors.mp hvm).1
  have ht := (lt_log_iff_exp_lt (by exact_mod_cast hp'.pos : (0:ℝ)<p)).mp
    (J.later hr hi hj' hn hp' hd')
  have hu := ht.le.trans (Nat.cast_le.mpr (Nat.le_of_dvd (by omega : 0<v) hd))
  exact ⟨(exp_le_exp.mpr hl).trans hu,by exact_mod_cast hw.trans hu⟩

end Frame

namespace Experiment
def fee (a N K H : ℕ) := (wheel a N (K+1) H).divisors.card * 2^N

def cheap (a N K H : ℕ) (y : ℝ) :=
  (N:ℝ)*(N*(K*((fee a N K H:ℝ)*exp (y/4)*(exp (y/4)*(8*exp (-2*y)))))) ≤ 1/8

theorem affordable (a N K H : ℕ) : ∀ᶠ y : ℝ in atTop, cheap a N K H y := by
  filter_upwards [Cube.shrink (by norm_num : (0:ℝ)<3/2)
    (64*(N:ℝ)*N*K*fee a N K H)] with y hy
  have he : exp (y/4)*exp (y/4)*exp (-2*y) = (exp (3/2*y))⁻¹ := by
    rw [← exp_add,← exp_add,← exp_neg];congr 1;ring
  unfold cheap
  have h' := mul_le_mul_of_nonneg_right hy (inv_pos.mpr (exp_pos (3/2*y))).le
  rw [mul_inv_cancel₀ (exp_pos _).ne',← he] at h'
  linarith

variable (T : Experiment U f b X y)

theorem loss (J : Frame U V) (hr : U.Placed V r) (hb : cheap a N K H y)
    (hs : ∀ i ∈ U.tab.rows, ∀ j ∈ Icc 1 K, U.tab.s i j ≤ 2*J.P.R)
    (hl : 3*y ≤ J.cut) (hw : 3*(U.W V:ℝ) ≤ exp J.cut) (hv : 256*√J.τ ≤ y) :
    (J.draw r).Loss T.bad (1/8) := by
  have each (i) (hi : i ∈ U.tab.rows) (k) (_ : k ∈ U.tab.rows) (j) (hj : j ∈ Icc 1 K) :
      (J.draw r).Loss (hits (U.tab.s i j) (U.known i j) (U.tab.p i) (U.tab.p k) (T.E j))
        ((fee a N K H:ℝ)*exp (y/4)*(exp (y/4)*(8*exp (-2*y)))) := by
    refine ((J.track hr hi hj (hs i hi j hj) hl hw hv).affected (T.narrow i k)).weaken ?_
    have hg : ((U.known i j).divisors.card:ℝ) ≤
        (fee a N K H:ℝ)*(U.train.m j).divisors.card := by exact_mod_cast U.count_known i hj
    exact mul_le_mul (hg.trans (mul_le_mul_of_nonneg_left (T.cost j hj) (by positivity)))
      (mul_le_mul_of_nonneg_right (T.mass j hj) (by positivity)) (by positivity) (by positivity)
  refine (Sample.loss_list (fun i hi => Sample.loss_list (fun k hk =>
    Sample.loss_list (each i hi k hk)))).weaken ?_
  rw [T.full,Nat.card_Icc,Nat.add_sub_cancel]
  exact hb

end Experiment
end LambertVariation.Congruence
