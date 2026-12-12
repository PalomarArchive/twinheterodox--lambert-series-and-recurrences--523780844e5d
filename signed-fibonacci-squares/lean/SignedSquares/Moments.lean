module

public import SignedSquares.Euler
public import SignedSquares.Nodes
public import LambertAlgebraic.Moments

@[expose] public section
noncomputable section
namespace SignedSquares
open Polynomial Finset QChi3.Denom Filter Topology
variable {z : ℂ} {P : ℂ[X]}

open LambertAlgebraic (norm_base inv_small affine_zero euler euler_pow sum_formula)

def moment (z : ℂ) (P : ℂ[X]) (m l : ℕ) :=
  ∑ i ∈ P.support, P.coeff i * nu z (i+l) * (z⁻¹^m)^i

theorem moment_scaled (z : ℂ) (P : ℂ[X]) (m l : ℕ) :
    scaled z m (X^l * P) = moment z P m l * (z⁻¹^m)^l := by
  rw [sum_formula,moment,sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [scaled_pow,pow_add];ring

theorem moment_limit (hz : 1 < ‖z‖) (P : ℂ[X]) (m : ℕ) :
    Tendsto (moment z P m) atTop (𝓝 0) := by
  have h (i : ℕ) : Tendsto (fun l : ℕ ↦ P.coeff i * nu z (i+l) * (z⁻¹^m)^i)
      atTop (𝓝 0) := by
    simpa [Function.comp_def,add_comm] using ((((nu_summable hz).tendsto_atTop_zero.comp
      (tendsto_add_atTop_nat i)).const_mul (P.coeff i)).mul_const ((z⁻¹^m)^i))
  unfold moment;simpa only [sum_const_zero] using tendsto_finsetSum P.support (fun i _ ↦ h i)

theorem eval_euler_shift (x : ℂ) (l : ℕ) (P : ℂ[X]) :
    (euler (X^l*P)).eval x = (P.eval x*l+(euler P).eval x)*x^l := by
  have hx := euler_pow l
  change X * derivative (X^l : ℂ[X]) = _ at hx
  have he := congrArg (fun Q : ℂ[X] ↦ Q.eval x) hx
  simp only [eval_mul,eval_X,eval_smul,smul_eq_mul,eval_pow] at he
  change (X * derivative _).eval x = _
  rw [derivative_mul,mul_add,eval_add,eval_mul,eval_mul,eval_mul,eval_mul,eval_X,eval_pow,eval_X]
  simp only [euler,LinearMap.comp_apply,LinearMap.mulLeft_apply,eval_mul,eval_X]
  linear_combination P.eval x * he

theorem moment_propagate (hz : 1 < ‖z‖) (m : ℕ) (h : ∀ l, moment z P m l = 0) :
    P.eval (z⁻¹^(m+1)) = 0 ∧ ∀ l, moment z P (m+3) l = 0 := by
  let x := z⁻¹^(m+1)
  let y := z⁻¹^(m+2)
  let f (l : ℕ) := P.eval y*l+(euler P).eval y
  let g (l : ℕ) := P.eval x*l+(euler P).eval x
  have hq : z⁻¹ ≠ 0 := inv_ne_zero (norm_base hz)
  have step (l : ℕ) : (f l - moment z P (m+3) l * (z⁻¹)^l) * (z⁻¹)^l = g l := by
    have he := scaled_step hz m (X^l * P)
    rw [moment_scaled,h,zero_mul,moment_scaled,eval_euler_shift,eval_euler_shift,
      show m+3=m+1+2 by omega,pow_add z⁻¹ (m+1) 2,mul_pow,
      show m+2=m+1+1 by omega,pow_succ z⁻¹ (m+1),mul_pow] at he
    apply mul_right_cancel₀ (pow_ne_zero l (pow_ne_zero (m+1) hq))
    unfold f g x y
    rw [show m+2=m+1+1 by omega,pow_succ z⁻¹ (m+1)]
    linear_combination he
  have hl := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (inv_small hz)
  have ht := (moment_limit hz P (m+3)).mul hl
  rw [zero_mul] at ht
  have hf : Tendsto (fun l ↦ f l * (z⁻¹)^l) atTop (𝓝 0) := by
    have hl' := (summable_pow_mul_geometric_of_norm_lt_one 1 (inv_small hz)).tendsto_atTop_zero
    simp only [pow_one] at hl'
    have hv := (hl'.const_mul (P.eval y)).add (hl.const_mul ((euler P).eval y))
    simpa only [f,add_mul,mul_assoc,mul_zero,add_zero] using hv
  have hg := hf.sub (ht.mul hl)
  rw [zero_mul,sub_zero] at hg
  obtain ⟨ha,hb⟩ := affine_zero (show Tendsto g atTop (𝓝 0) from
    hg.congr (fun l ↦ by simpa only [sub_mul] using step l))
  have he (l : ℕ) : moment z P (m+3) l * (z⁻¹)^l = f l := by
    have hu := step l
    simp only [g,ha,hb,zero_mul,add_zero] at hu
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right (pow_ne_zero _ hq))).symm
  obtain ⟨hc,hd⟩ := affine_zero (show Tendsto f atTop (𝓝 0) from ht.congr he)
  refine ⟨ha,fun l ↦ ?_⟩
  have hv := he l
  simp only [f,hc,hd,zero_mul,add_zero] at hv
  exact (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hq)

theorem shift_exists (hz : 1 < ‖z‖) (hp : P ≠ 0) :
    ∃ l : ℕ, LpolyLinear z (X^l*P) ≠ 0 := by
  by_contra! h
  have he (m : ℕ) : ∀ l, moment z P (3*m) l = 0 := by
    induction m with
    | zero => intro l;simpa only [moment,l_shift,mul_zero,pow_zero,one_pow,mul_one] using h l
    | succ m ih => rw [Nat.mul_succ]; exact (moment_propagate hz (3*m) ih).2
  have hi : Function.Injective (fun m : ℕ ↦ z⁻¹^(3*m+1)) := by
    intro a b e
    simp only [inv_pow,inv_inj] at e
    have ht := LambertAlgebraic.distinct_nodes hz e
    omega
  obtain ⟨m,hm⟩ := (hi.tendsto_cofinite.eventually (eventually_eval_ne_zero_cofinite hp)).exists
  exact hm (moment_propagate hz (3*m) (he m)).1

end SignedSquares
