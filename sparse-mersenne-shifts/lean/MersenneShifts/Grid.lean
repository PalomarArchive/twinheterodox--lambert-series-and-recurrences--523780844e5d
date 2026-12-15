module
public import MersenneShifts.Residues
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

variable {x : ℝ} {u v : Word} {m n t q : ℕ}

theorem plain_value {i : ℕ} (hi : 1 ≤ i) (hv : v i = 0 ∨ v i = 1) :
    0 ≤ value i (v i) := by
  rcases hv with h|h
  · simp [h,value]
  · rw [h, show value i 1 = ordinary i by simp [value,ordinary]]
    exact le_trans (by have := zp i; positivity) (ord_bounds hi).1

theorem plain_mono (h : Plain u v m n) (hl : m ≤ t) (ht : t ≤ n) :
    totalAt v t ≤ totalAt v n := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ ht)) ?_
  intro i hi he
  rw [Finset.mem_range] at hi he
  exact plain_value (by omega) (h.2 i (by omega) (by omega))

theorem grid (hm : m ≤ n) (hn : n+4 ≤ 2*t) (h : ∀ i, m < i → i ≤ n → v i = 0 ∨ v i = 1) :
    ∃ k : ℕ, let e := totalAt v n - totalAt v m - 16*k*z t^2
             0 ≤ e ∧ e ≤ 2/3*(z m^2-z n^2) := by
  induction n,hm using Nat.le_induction with
  | base => exact ⟨0,by simp⟩
  | succ n hm ih =>
    obtain ⟨k,hl,hu⟩ := ih (by omega) (fun i hi hi' => h i hi (by omega))
    rw [step_total]
    rcases h (n+1) (by omega) le_rfl with h0|h1
    · refine ⟨k,?_⟩
      dsimp only
      rw [h0,show value (n+1) 0 = 0 by simp [value],zs]
      constructor <;> linarith [sq_nonneg (z n)]
    · let r := 2*t-(n+1+4)
      have he : z (n+1) = 16*(2:ℝ)^r*z t^2 := by
        rw [← double_z, show 2*t = n+1+r+4 by unfold r; omega,z,z,pow_add,pow_add]
        have h2 : (1/2:ℝ)^r * 2^r = 1 := zinv r
        linear_combination (-(1/2:ℝ)^(n+1)) * h2
      have hl' := (ord_bounds (by omega : 1 ≤ n+1)).1
      have hu' : ordinary (n+1) ≤ z (n+1) + 2*z (n+1)^2 := by
        have hh := zhalf (by omega : 1 ≤ n+1)
        rw [ord_eq (by omega),div_le_iff₀ (by linarith : 0 < 1 - z (n+1))]
        linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (z (n+1)))]
      refine ⟨k+2^r,?_⟩
      dsimp only
      rw [h1,show value (n+1) 1 = ordinary (n+1) by simp [value,ordinary]]
      push_cast
      rw [zs n] at he hl' hu' ⊢
      constructor <;> linarith [sq_nonneg (z n)]

theorem failed_grid (h : Failed x u v t q) (hn : 12 ≤ n)
    (ht : n < t) (ht' : t+4 ≤ 2*n) (hq : q+4 ≤ 2*t)
    (hs : x - totalAt u t < 301/100*z n^2) :
    ∃ k : ℕ, let y := x - totalAt u t - 16*k*z t^2;
             -(4*z n^4) ≤ y ∧ y ≤ 11*z n^4 := by
  let j := 2*n-2
  have hj : t ≤ j := by unfold j; omega
  have hz : z j = 4*z n^2 := cutoff_z (by omega)
  have he := agree_total h.plain.1
  have h1 := h.upper
  have h2 := h.lower
  have hh := h.later
  have hu : totalAt v q - x < z q^2 := by
    linarith [(delta_short (by omega : 12 ≤ q)).2.2, sq_nonneg (z q)]
  have hq' : j < q := by
    by_contra! hbad
    obtain _|l := q
    · omega
    have hp := plain_mono (show Plain u v t l from ⟨h.plain.1,fun i hi h' => h.plain.2 i hi (by omega)⟩)
      le_rfl (by omega)
    rw [step_total,h.last,show value (l+1) 1 = ordinary (l+1) by simp [value,ordinary]] at h1
    linarith [za hbad,(tail_bounds (l+1)).1,sq_nonneg (z (l+1)),sq_nonneg (z n)]
  have hzq : z q^2 ≤ 4*z n^4 := by
    have htop : z q ≤ 2*z n^2 := by
      have hle := za hq'
      rw [zs j,hz] at hle
      linarith
    nlinarith [sq_le_sq' (show -(2*z n^2) ≤ z q by linarith [zp q,sq_nonneg (z n)]) htop]
  have ha : ∀ i, t < i → i ≤ j → value i (v i) = 0 := by
    intro i hi hij
    rcases h.plain.2 i hi (by omega) with h0|h1'
    · simp [h0,value]
    have hp : totalAt v t + value i (v i) ≤ totalAt v q := by
      have hsub : insert i (Finset.range (t+1)) ⊆ Finset.range (q+1) := by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_range] at hk ⊢
        omega
      rw [add_comm,totalAt,← Finset.sum_insert (f:=fun k => value k (v k)) (by simp; omega : i ∉ Finset.range (t+1))]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro l hl hl'
      simp only [Finset.mem_insert,Finset.mem_range] at hl hl'
      exact plain_value (by omega) (h.plain.2 l (by omega) (by omega))
    rw [h1',show value i 1 = ordinary i by simp [value,ordinary]] at hp
    have hz' := za hij
    nlinarith [(ord_bounds (by omega : 1 ≤ i)).1,za (by omega : i ≤ q),zp q,zp n]
  have hev : totalAt v j = totalAt u t := by
    rw [← he]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj)) ?_
    intro i hi hi'
    simp only [Finset.mem_range] at hi hi'
    exact ha i (by omega) (by omega)
  obtain ⟨k,hl,hr⟩ := grid (m:=j) hq'.le hq (fun i hi hi' => h.plain.2 i (by omega) hi')
  rw [hev] at hl hr
  rw [hz] at hr
  exact ⟨k, by dsimp only; constructor <;> linarith [sq_nonneg (z q),pow_pos (zp n) 4]⟩

end MersenneShifts.Stages
