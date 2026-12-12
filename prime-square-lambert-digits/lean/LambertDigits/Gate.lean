module

public import LambertDigits.Invariant

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def gate (M u : ℕ) (x : Ω) : ℝ := if residue M x = u then M else 0

theorem gate_continuous (M u : ℕ) : Continuous (gate M u) :=
  (continuous_of_discreteTopology (f := fun v => if v=u then (M:ℝ) else 0)).comp
    (continuous_residue M)

theorem gate_nonneg (M u : ℕ) (x : Ω) : 0 ≤ gate M u x := by unfold gate;split <;> positivity

theorem gate_mean (M u : ℕ) (hu : u < M) : ∫ x, gate M u x ∂uniform = 1 := by
  have hM : 0 < M := by omega
  rw [show (∫ x, gate M u x ∂uniform) = _ from integrate_residue M hM
    (fun n => if n=u then (M:ℝ) else 0),sum_ite_eq' (range M) u (fun _ => (M:ℝ)),
    ite_eq_left (mem_range.mpr hu),div_self (by positivity)]

theorem gate_shift (M u i : ℕ) (x : Ω) (hM : 0 < M) :
    gate M u ((M*i) • step+x) = gate M u x := by
  rw [gate,gate,residue_shift _ _ hM,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_right ..),
    zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (residue_lt _ hM x)]

theorem gate_average (F : Ω → ℝ) (hF : Continuous F) (M q u : ℕ) (hu : u < M)
    (hq : 0 < q) (B : ℝ)
    (h : ∀ x : Ω, residue M x = u → ∑ i ∈ range q, F ((M*i) • step+x) ≤ q*B) :
    ∫ x, gate M u x * F x ∂uniform ≤ B := by
  let G := fun (i : ℕ) (x : Ω) => gate M u ((M*i) • step+x)*F ((M*i) • step+x)
  have ht : ∀ i ∈ range q, Integrable (G i) uniform := by
    intro i _
    have hc := ((gate_continuous M u).mul hF).comp
      ((continuous_const (y:=(M*i) • step)).add continuous_id)
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  have hr : ∀ i, ∫ x, G i x ∂uniform = ∫ x, gate M u x * F x ∂uniform :=
    fun i => integral_add_left_eq_self (fun x => gate M u x * F x) ((M*i) • step)
  have he : (∫ x, ∑ i ∈ range q, G i x ∂uniform) ≤ ∫ x, gate M u x * (q*B) ∂uniform := by
    apply integral_mono (integrable_finsetSum _ ht)
      (integrableOn_univ.mp (((gate_continuous M u).mul continuous_const).continuousOn.integrableOn_compact
        isCompact_univ))
    intro x
    simp only [G,gate_shift M u _ x (by omega),← mul_sum]
    by_cases hh : residue M x = u
    · exact mul_le_mul_of_nonneg_left (h x hh) (gate_nonneg ..)
    simp [gate,hh]
  rw [integral_finsetSum _ ht,integral_mul_const,gate_mean _ _ hu,one_mul] at he
  simp_rw [hr,sum_const,card_range,nsmul_eq_mul] at he
  exact (mul_le_mul_iff_of_pos_left (by positivity : (0:ℝ) < q)).mp he

theorem conditional_mean (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (M u d : ℕ) (hu : u < M)
    (hd : 0 < d) (hg : d.gcd M ∣ u ∨ a d = 0) :
    ∫ x, gate M u x * |randomTerm b a d x| ∂uniform ≤ 2 * weight a d := by
  let g := d.gcd M
  let q := d/g
  have hM : 0 < M := by omega
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have he : g ∣ d := Nat.gcd_dvd_left ..
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hd he) hp
  rcases hg with hg|hg
  swap
  · simp [randomTerm,hg,weight]
  apply gate_average (fun x => |randomTerm b a d x|) (term_continuous b a d).abs M q u hu hq
  intro x hx
  let k := residue d x
  have hk : k%g = 0 := by
    rw [show k%g = _ from compatible_mod g d hp hd he x,
      ← compatible_mod g M hp hM (Nat.gcd_dvd_right ..) x,hx]
    exact Nat.mod_eq_zero_of_dvd hg
  have hr : ∀ i, |randomTerm b a d ((M*i) • step+x)| =
      |(a d:ℝ)| * SparseLambert.kernel b d (k+M*i) := by
    intro i
    rw [randomTerm,residue_shift _ _ hd,phase_period,add_comm (M*i),abs_mul]
    exact congrArg (|(a d:ℝ)| * ·) (abs_of_nonneg (SparseLambert.nonnegative b d (k+M*i) hb))
  simp_rw [hr,← mul_sum]
  have hh : (g:ℝ)*SparseLambert.kernel b g k ≤ 2 := by
    have ht := SparseLambert.elementary b g 0 hb
    simpa [SparseLambert.kernel,hk] using ht
  have hgd : (q:ℝ)*g = d := by exact_mod_cast Nat.div_mul_cancel he
  apply (mul_le_mul_of_nonneg_left (SparseLambert.period b d M k hb hd) (abs_nonneg (a d:ℝ))).trans
  change _ * SparseLambert.kernel b g k ≤ _
  have hj := mul_le_mul_of_nonneg_left hh (abs_nonneg (a d:ℝ))
  rw [weight,← hgd]
  field_simp
  linarith

end LambertDigits
