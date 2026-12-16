module

public import HigherLucas.Blocks

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real Filter

open scoped Topology

lemma dominate {f : ℕ → ℝ} {S q : ℝ} (d N : ℕ) (h : HasSum (fun j ↦ 4*f j) S)
    (hv : ∀ j < N, f j = 0)
    (hp : 0 < q) (hq : q < 1/2) (ht : q*16^d ≤ 1/256)
    (hb : ∀ j, N ≤ j → q^(j+1)/64 ≤ |f j| ∧ |f j| ≤ q^(j+1)*16^d) :
    q^(N+1)/32 ≤ |S| ∧ |S| ≤ q^(N+1)*(4*16^d+1) := by
  have hf := (hasSum_nat_add_iff' (f:=fun j ↦ 4*f j) (N+1)).mpr h
  rw [sum_range_succ, sum_eq_zero (fun j hj ↦ by rw [hv j (mem_range.mp hj),mul_zero]),
    zero_add] at hf
  have hg := (hasSum_geometric_of_lt_one hp.le (by linarith : q < 1)).mul_left
    (q^(N+1) * (4 * (q*16^d)))
  have H := hf.norm_le_of_bounded hg (by
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    refine (mul_le_mul_of_nonneg_left (hb _ (show N ≤ j+(N+1) by omega)).2 (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [pow_add,pow_add]
    exact le_of_eq (by ring))
  rw [Real.norm_eq_abs,mul_assoc (q^(N+1))] at H
  have he : 4 * (q*16^d) * (1-q)⁻¹ ≤ 1/32 := by
    rw [←div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 1-q)]
    linarith
  have H' := H.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h1 := abs_sub_abs_le_abs_sub S (4 * f N)
  have h2 := abs_sub_abs_le_abs_sub (4*f N) S
  rw [abs_sub_comm (4*f N) S] at h2
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at h1 h2
  obtain ⟨hl,hu⟩ := hb N le_rfl
  constructor <;> linarith [show 0 < q^(N+1) by positivity]

variable {b : ℝ} {m k r A : ℕ}

lemma step_small (h : Base b) (hr : 2*r < A) :
    Tendsto (fun k ↦ step b k A r) atTop (𝓝 0) := by
  have hi := inv_lt_one_of_one_lt₀ h.lt
  have hp := h.pos
  apply (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ b⁻¹^2)
    (pow_lt_one₀ (by positivity) hi (by decide : 2 ≠ 0))).comp
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  have hx : k*(2*r+1) ≤ k*A := Nat.mul_le_mul_left k hr
  rw [mul_add,mul_one,←mul_assoc,mul_comm k 2] at hx
  unfold degreeShift
  omega

def total (b : ℝ) (m k r : ℕ) :=
  ∑ i ∈ range k, ∑ s ∈ range (2*m+1), atom b m k r i s

theorem total_bounds (h : Base b) (hr : 0 < r) (hm : r ≤ m) :
    ∀ᶠ k in atTop, step b k (2*m+1) r ^ (2*k*r+1)/32 ≤ |total b m k r| ∧
      |total b m k r| ≤ step b k (2*m+1) r ^ (2*k*r+1)*(4*16^(2*m+1)+1) := by
  have ht := step_small h (show 2*r < 2*m+1 by omega)
  have hp := h.pos
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (ht.mul_const (16^(2*m+1))).eventually (gt_mem_nhds (by norm_num : (0:ℝ)*16^(2*m+1) < 1/256))]
    with k hk hq ht'
  exact dominate (2*m+1) _ (linear_form h.lt hk hm) (sample_vanish hk (by omega))
    (by unfold step; positivity) hq (le_of_lt ht') (fun _ hj ↦ sample_bounds h hr hj _)

end HigherLucas
