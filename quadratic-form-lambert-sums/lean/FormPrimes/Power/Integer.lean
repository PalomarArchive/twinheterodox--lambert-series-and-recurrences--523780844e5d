module

public import FormPrimes.Power.Divisors

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Real Filter
open scoped Classical Topology

/-- Multiply the entire sequence once to work with integral readings. -/
theorem whole_sequence {a : ℕ → ℤ} {b : ℕ} (hb : 2 ≤ b) (ha : Bounded a)
    (hq : ∃ q : ℚ, value b a = q) :
    ∃ f : ℕ → ℤ, Bounded f ∧ support f = support a ∧ (∀ i j, f i = f j ↔ a i = a j) ∧
      AllWhole b (contribution f) := by
  obtain ⟨q,hq⟩ := hq
  obtain ⟨C,hC⟩ := ha
  let f (m) := (q.den:ℤ)*a m
  have h (m) : |f m| ≤ (↑(q.den*C:ℕ):ℤ) := by
    unfold f
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hC m) (by positivity)
  refine ⟨f,⟨_,h⟩,funext (fun m => propext ?_),fun i j => ?_,Whole.tails ⟨q.num,?_⟩ hb⟩
  · simp [support,f,q.den_ne_zero]
  · exact mul_right_inj' (by exact_mod_cast q.den_ne_zero : (q.den:ℤ) ≠ 0)
  · have he : value b f = (q.num:ℝ) := by
      have hq' : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      simp only [f,value,Int.cast_mul,Int.cast_natCast,mul_div_assoc,tsum_mul_left]
      change (q.den:ℝ) * value b a = _
      rw [hq,Rat.cast_def]
      field_simp
    rw [← he]
    exact (expansion hb h).2

def readDigit (a : ℕ → ℤ) (b : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℝ :=
  (contribution a (d (i+1)):ℝ) / (b:ℝ)^(i+1)

def preview (a : ℕ → ℤ) (b : ℕ) (d : ℕ → ℕ) (J : ℕ) : ℝ :=
  ∑ i ∈ range J, readDigit a b d i

theorem central_gap {m C b : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hC : |z| ≤ C) (h : C < b^m) (k : ℤ) :
    1 / (b:ℝ)^m ≤ |(k:ℝ) - z / (b:ℝ)^m| := by
  have hp : 0 < (b:ℝ)^m := by exact_mod_cast (show 0 < b^m by omega)
  have hn : k*(b:ℤ)^m - z ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    have hk : k ≠ 0 := by rintro rfl; simp at he'; exact hz he'.symm
    have hu : (1:ℤ) ≤ |k| := by have := abs_pos.mpr hk; omega
    have hl := mul_le_mul_of_nonneg_right hu (show 0 ≤ (b:ℤ)^m by positivity)
    rw [← he', abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b:ℤ)^m)] at hC
    have h' : (C:ℤ) < (b:ℤ)^m := by exact_mod_cast h
    linarith
  have hv : (1:ℝ) ≤ |(k:ℝ)*(b:ℝ)^m-z| := by
    exact_mod_cast (show (1:ℤ) ≤ |k*(b:ℤ)^m-z| by have := abs_pos.mpr hn; omega)
  rw [← mul_div_cancel_right₀ (k:ℝ) hp.ne',← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right hv hp.le

def close (a : ℕ → ℤ) (b : ℕ) (d : ℕ → ℕ) (J : ℕ) (ε : ℝ) :=
  ∃ k : ℤ, |(k:ℝ) - preview a b d J| < ε

theorem finite_geometric {K ε : ℝ} (hK : 0 < K) (he : 0 < ε) :
    ∃ L : ℕ, ∀ (J m : ℕ) (g : ℕ → ℝ),
      (∀ i < J, g i = 0 ∨ (m+L ≤ i+1 ∧ |g i| ≤ K * rho^(i+1-m))) →
      |∑ i ∈ range J, g i| < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt).const_mul
    (K * (1-rho)⁻¹)
  rw [mul_zero] at ht
  obtain ⟨L,hL⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨L,fun J m g h => ?_⟩
  let S := (range J).filter (fun i => m+L ≤ i+1)
  let f (i : ℕ) := i+1-(m+L)
  have hi : Set.InjOn f ↑S := by
    intro i h1 j h2 h3
    have hu := (mem_filter.mp h1).2
    have hv := (mem_filter.mp h2).2
    unfold f at h3
    omega
  have hp := rho_pos
  have hgm := hasSum_geometric_of_lt_one hp.le rho_lt
  have hsg := (hgm.mul_left (K * rho^L))
  have ht' (i : ℕ) : 0 ≤ K * rho^L * rho^i := by positivity
  calc
    _ = |∑ i ∈ S, g i| := by
      congr 1
      symm
      apply sum_subset (filter_subset _ _)
      intro i h1 h2
      exact (h i (mem_range.mp h1)).resolve_right fun hu => h2 (mem_filter.mpr ⟨h1,hu.1⟩)
    _ ≤ ∑ i ∈ S, |g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S.image f, K*rho^L*rho^i := by
      rw [sum_image hi]
      refine sum_le_sum fun i h1 => ?_
      have hl := (mem_filter.mp h1).2
      rcases h i (mem_range.mp (mem_filter.mp h1).1) with hz|hu
      · rw [hz,abs_zero]; exact ht' _
      rw [mul_assoc,← pow_add,show L+f i = i+1-m by unfold f; omega]
      exact hu.2
    _ ≤ K*rho^L*(1-rho)⁻¹ := hsg.tsum_eq ▸ hsg.summable.sum_le_tsum _ (fun i _ => ht' i)
    _ < _ := by rwa [mul_right_comm]

end PowerClasses
