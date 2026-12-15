module
public import MersenneShifts.Endgame
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts
namespace Stages.Binary

/-- The two continuations cannot both be trapped. Take the earlier
of their two full blocks and use R = 256 to have enough primes. -/
theorem separation : Separation 256 256 := by
  intro K j H hK hj hj' hH x A B n l T U h
  let C := 4*K
  let L := C*j
  let M := 2^(10*C)
  have hs : Scale j L C M := scale (by unfold C; omega) hj hj'
  have hL : L = 4*(K*j) := by unfold L C; ring
  have hj5 : 12 ≤ j := by
    obtain ⟨_,_,h1,h2⟩ := hs.basic
    have := (Nat.pow_le_pow_right h2 (by decide : 1 ≤ 10)).trans h1
    rw [pow_one] at this
    omega
  let S := shifts B j l ∪ shifts A j n
  let t := min T U
  have hq : j ≤ 2*j-4 := by omega
  have hT := h.left.distance
  have hU := (Nat.mul_le_mul_left (2^256) hq).trans h.right.distance
  have ht : 2^256*j ≤ t := le_min hT hU
  have hst : j ≤ t := (Nat.le_mul_of_pos_left j (by positivity : 0 < (2:ℕ)^256)).trans ht
  have hn : 5*t ≤ n := (Nat.mul_le_mul_left 5 (min_le_left _ _)).trans h.left.through
  have hl : 5*t ≤ l := (Nat.mul_le_mul_left 5 (min_le_right _ _)).trans h.right.through
  have hn' := h.horizonA
  have hl' := h.horizonB
  have h1 : Side x B S j (2*j-4) l :=
    ⟨h.right.chain,h.oldB,by omega,hq,by omega,subset_union_left⟩
  have h2 : Side x A S j j n := ⟨h.left.chain,h.oldA,by omega,le_rfl,by omega,subset_union_right⟩
  have hcost : S.card ≤ 550 := by
    have hu := shift_bound h.before h.first (by omega : j ≤ l)
    have hv := shift_bound (fun _ _ => rfl) h.first (by omega : j ≤ n)
    have := h.boundA
    have := h.boundB
    apply (card_union_le _ _).trans
    omega
  have hS : ∀ i ∈ S, j ≤ i := by
    intro i hi
    rcases mem_union.mp hi with h'|h' <;> exact (mem_Icc.mp (mem_filter.mp h').1).1
  have ha : Trials x A j n L := by
    intro i hi hi' he hh
    obtain ⟨z,hz,w,hw⟩ := h.allA _ hi hi' he hh
    exact ⟨z,by omega,w,hw⟩
  have hb : Trials x B j l L := by
    intro i hi hi' he hh
    obtain ⟨z,hz,w,hw⟩ := h.allB _ hi hi' he hh
    exact ⟨z,by omega,w,hw⟩
  have hu := few hs (by omega) hb
  have hv := few hs (by omega) ha
  obtain ⟨V,hf⟩ := bridge hs h1 h2 h.before hl hn (by omega) (by omega) hst
    (by omega) hu hv hcost hS
  apply hf.finish h1 h2 hl hn hu hv h.other h.first (h.early.2 _ (by omega) (by omega))
    (h.left.chain.first (by omega)) _ ht hcost
  intro i hi hi'
  rcases le_total T U with e|e
  · rw [show t=T from min_eq_left e] at hi hi'
    exact .inr (h.left.selected i hi hi')
  · rw [show t=U from min_eq_right e] at hi hi'
    exact .inl (h.right.selected i hi hi')

end Stages.Binary

/-- Theorem 1(iii). One expansion per target, with spacing and an absolute
constant and cutoff in the bound on the number of changed denominators. -/
theorem sparse_changes :
    ∃ B N : ℕ, 0 < B ∧ ∀ x : ℝ, (0 < x ∧ x ≤ tail 3) ∨ x = 1/2 →
      ∃ u : ℕ → ℝ, Expansion x u ∧ (∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4) ∧
      (∀ i j : ℕ, i < j → 1 < u i → 1 < u j → 2*i ≤ j+2) ∧
      ∀ X : ℕ, N ≤ X → (count u X:ℝ) ≤ B*(Real.log X / Real.log (Real.log X)) := by
  obtain ⟨B,N,h⟩ := Stages.reduce Stages.Binary.separation
  refine ⟨9*B+1,max N 16,by omega,?_⟩
  intro x hx
  obtain ⟨u,he,ha,hs,hc⟩ := h x hx
  refine ⟨u,he,ha,hs,?_⟩
  intro X hX
  apply (hc X (by omega)).trans
  apply mul_le_mul_of_nonneg_right (by push_cast; linarith)
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h1
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
    (by exact_mod_cast (show 2^4 ≤ X by omega) : (2:ℝ)^4 ≤ X)
  rw [Real.log_pow] at h2
  norm_num at h2
  exact div_nonneg (by linarith) (Real.log_nonneg (by linarith))

end MersenneShifts
