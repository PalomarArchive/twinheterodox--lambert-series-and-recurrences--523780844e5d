module

public import HigherLucas.Convergence
public import HigherLucas.Kernel
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real


variable {q : ℝ}

def doubleTerm (q : ℝ) (k : ℕ) (p : ℕ × ℕ) : ℝ :=
  (-1:ℝ)^p.1 * ((((p.2:ℝ)+1)^k) * (q^(2*p.1+1))^(p.2+1))

lemma double_abs (hq : 0 < q) (hq' : q < 1) (k : ℕ) :
    Summable (doubleTerm q k) := by
  have hi : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq]
  have hs : Summable (fun n : ℕ ↦ (n : ℝ)^k * q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hi
  have ht : Summable (fun n : ℕ ↦ ((n:ℝ)+1)^k * q^(n+1)) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)^k * q^n) 1).mpr hs
  have hm := (summable_geometric_of_norm_lt_one hi).mul_of_nonneg ht
    (fun i ↦ by dsimp; positivity) (fun j ↦ by dsimp; positivity)
  refine Summable.of_norm_bounded hm ?_
  rintro ⟨i,j⟩
  simp only [doubleTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, abs_of_pos hq, abs_of_pos (show 0 < (j:ℝ)+1 by positivity)]
  rw [mul_left_comm, ← pow_add, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq'.le (by nlinarith)) (by positivity)

lemma double_row (hq : 0 < q) (hq' : q < 1) (k j : ℕ) :
    HasSum (fun i : ℕ ↦ doubleTerm q k (i,j))
      (((j:ℝ)+1)^k * q^(j+1) / (1+q^(2*(j+1)))) := by
  have hh : ‖-(q^(2*(j+1)))‖ < 1 := by
    rw [norm_neg, norm_pow,Real.norm_eq_abs,abs_of_pos hq]
    exact pow_lt_one₀ hq.le hq' (by omega)
  convert (hasSum_geometric_of_norm_lt_one hh).mul_left (((j:ℝ)+1)^k * q^(j+1)) using 1
  · funext i
    unfold doubleTerm
    dsimp only
    rw [←neg_one_mul (q^(2*(j+1))),mul_pow,←pow_mul,←pow_mul,
      show (2*i+1)*(j+1) = (j+1)+2*(j+1)*i by ring,pow_add]
    ring
  · rw [sub_neg_eq_add,div_eq_mul_inv]

theorem weight_expansion (hq : 0 < q) (hq' : q < 1) (i : ℕ) :
    HasSum (fun l : ℕ ↦ ∑' j : ℕ, doubleTerm q (2*i+1) (l,j)) (value q⁻¹ (i+1)) := by
  have hh := double_abs hq hq' (2*i+1)
  have hv := hh.prod_symm.hasSum.prod_fiberwise (double_row hq hq' (2*i+1))
  have eq : (∑' p : ℕ × ℕ, doubleTerm q (2*i+1) p.swap) = ∑' p, doubleTerm q (2*i+1) p :=
    Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) (doubleTerm q (2*i+1))
  rw [as_q_beta q hq _ (by omega),show 2*(i+1)-1=2*i+1 by omega,
    hv.tsum_eq, eq]
  exact hh.hasSum.prod_fiberwise fun l ↦ (hh.prod_factor l).hasSum

end HigherLucas
