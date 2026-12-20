module

public import LambertVariation.Common
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

abbrev Test (I : Type) := (I → ℕ) → ℝ

variable {I : Type} [Fintype I] {R K L : ℕ} {f g : Test I}

def point {I : Type} {R : ℕ} (x : I → Fin R) : I → ℕ := fun i => x i

def mean (R : ℕ) (f : Test I) := 𝔼 x : I → Fin R, f (point x)
def repeats {I : Type} (K : ℕ) (f : Test I) :=
  ∀ x y : I → ℕ, (∀ i, x i ≡ y i [MOD K]) → f x = f y

theorem mean_eq (R : ℕ) (f : Test I) :
    mean R f = (∑ x : I → Fin R, f (point x))/(R:ℝ)^Fintype.card I := by
  rw [mean,Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

theorem mean_one (I : Type) [Fintype I] (hR : 0 < R) : mean R (1 : Test I) = 1 := by
  let : NeZero R := ⟨hR.ne'⟩
  exact expect_const univ_nonempty _

theorem mean_mono (R : ℕ) (h : ∀ x, f x ≤ g x) : mean R f ≤ mean R g :=
  expect_le_expect fun _ _ => h _

theorem split_mask (hK : 0 < K) (hf : repeats K f) (x : I → ℕ) :
    f x = ∑ a : I → Fin K, f (point a) * ∏ i, mark (x i ≡ point a i [MOD K]) := by
  let y : I → Fin K := fun i => ⟨x i%K,Nat.mod_lt _ hK⟩
  have ho (i) : x i ≡ point y i [MOD K] := (Nat.mod_mod _ _).symm
  rw [sum_eq_single_of_mem y (mem_univ _) (fun b _ hb => ?_)]
  · rw [prod_eq_one (fun i _ => mark_yes (ho i)),mul_one]
    exact hf _ _ ho
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    have hn : ¬ x i ≡ point b i [MOD K] := by
      intro he
      apply hi
      exact Fin.ext ((Nat.mod_eq_of_lt (b i).isLt).symm.trans he.symm)
    rw [prod_eq_zero (mem_univ i) (mark_no hn),mul_zero]

theorem count_rect (R : ℕ) (u : I → ℕ → ℝ) :
    (∑ x : I → Fin R, ∏ i, u i (point x i)) = ∏ i, ∑ n ∈ range R, u i n := by
  simp only [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.prod_sum (fun i (n : Fin R) => u i n)).symm

theorem mean_period (hK : 0 < K) (hf : repeats K f) (R : ℕ) :
    mean R f = (∑ a : I → Fin K, f (point a) * ∏ i, test R K (point a i) 1) /
      (R:ℝ)^Fintype.card I := by
  rw [mean_eq]
  conv_lhs => enter [1,2,x]; rw [split_mask hK hf]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum,count_rect (u:=fun i n => mark (n ≡ point a i [MOD K]))]
  simp only [test,Pi.one_apply,mul_one]

theorem independent (hK : 0 < K) (hL : 0 < L) (hc : K.Coprime L)
    (hf : repeats K f) (hg : repeats L g) (hd : K*L ∣ R) (hR : 0 < R) :
    mean R (f*g) = mean K f * mean L g := by
  let z (a : I → Fin K) (b : I → Fin L) (i : I) :=
    (Nat.chineseRemainder hc (point a i) (point b i)).val
  have eqn (x : I → ℕ) :
      (f*g) x = ∑ a : I → Fin K, ∑ b : I → Fin L, (f (point a)*g (point b)) *
        ∏ i, mark (x i ≡ z a b i [MOD K*L]) := by
    rw [Pi.mul_apply,split_mask hK hf,split_mask hL hg,sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_mul_mul_comm,← prod_mul_distrib]
    simp only [mark_pair,crt hc,z]
  rw [mean_eq,mean_eq,mean_eq,div_mul_div_comm,sum_mul_sum]
  conv_lhs => enter [1,2,x]; rw [eqn]
  rw [sum_comm,div_eq_mul_inv,div_eq_mul_inv,sum_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,sum_mul,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum,count_rect (u:=fun i n => mark (n ≡ z a b i [MOD K*L]))]
  have he (i) : (∑ n ∈ range R, mark (n ≡ z a b i [MOD K*L])) = R / (↑(K*L:ℕ):ℝ) := by
    simpa only [test,Pi.one_apply,mul_one] using ap_exact (z a b i) (Nat.mul_pos hK hL) hd
  simp only [he,prod_const,card_univ,Nat.cast_mul,div_pow,mul_pow]
  field_simp

end LambertVariation.Mesh
