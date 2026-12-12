module

public import LambertDigits.Space

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem compatible_mod (d M : ℕ) (hd : 0 < d) (hM : 0 < M) (h : d ∣ M)
    (x : Ω) : residue M x % d = residue d x := by
  refine dense_steps.induction_on x (isClosed_eq ?_ (continuous_residue d)) ?_
  · exact (continuous_of_discreteTopology (f := fun i : ℕ => i%d)).comp (continuous_residue M)
  intro z
  cases M with
  | zero => omega
  | succ k =>
    cases d with
    | zero => omega
    | succ j =>
      change (z • (1:ZMod (k+1))).val % (j+1) = (z • (1:ZMod (j+1))).val
      rw [zsmul_one,zsmul_one,← ZMod.val_natCast,ZMod.natCast_val,ZMod.cast_intCast h]

theorem rotate_sum (d k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range d, f ((j+k)%d)) = ∑ j ∈ range d, f j := by
  let F := fun j : ℕ => f (j%d)
  have h : (∑ j ∈ range d, F (k+j)) = ∑ j ∈ range d, F j := by
    have he := sum_range_add F k d
    rw [add_comm k d,sum_range_add] at he
    have hr : ∀ i, F (d+i) = F i := fun i => by simp [F]
    simp_rw [hr] at he
    linarith
  rw [show (∑ j ∈ range d, f ((j+k)%d)) = ∑ j ∈ range d, F (k+j) from
    sum_congr rfl (fun j _ => by rw [add_comm j k]),h]
  apply sum_congr rfl
  intro j hj
  rw [show F j = f (j%d) from rfl,Nat.mod_eq_of_lt (mem_range.mp hj)]

theorem integrate_residue (d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    ∫ x, f (residue d x) ∂uniform = (∑ j ∈ range d, f j) / d := by
  let F := fun x => f (residue d x)
  have hc : Continuous F := (continuous_of_discreteTopology (f:=f)).comp (continuous_residue d)
  let G := fun (j : ℕ) (x : Ω) => F (j • step+x)
  have hg : ∀ j : ℕ, Integrable (G j) uniform := by
    intro j
    exact integrableOn_univ.mp ((hc.comp ((continuous_const (y:=j • step)).add continuous_id)).continuousOn.integrableOn_compact
      isCompact_univ)
  have he : ∀ x, ∑ j ∈ range d, G j x = ∑ j ∈ range d, f j := by
    intro x
    simp only [G,F,residue_shift d _ hd]
    exact rotate_sum d _ f
  have hr : ∀ j : ℕ, ∫ x, G j x ∂uniform = ∫ x, F x ∂uniform :=
    fun j => integral_add_left_eq_self F (j • step)
  have h := integral_finsetSum (range d) (fun j _ => hg j)
  simp_rw [he,hr] at h
  rw [sum_const,card_range,nsmul_eq_mul,integral_const,probReal_univ,one_smul] at h
  exact (eq_div_iff (by positivity : (d:ℝ) ≠ 0)).mpr ((mul_comm ..).trans h.symm)

end LambertDigits
