module

public import PrimeLambert.Cube

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset


theorem one_hit (K H : ℕ) (V : Finset ℕ) (σ w : ℕ → ℤ) (q : ℕ)
    (R : ℕ × ℕ → ℕ) (hin : ∀ x ∈ (range H) ×ˢ V, R x < q)
    (hi : Set.InjOn R (↑((range H) ×ˢ V))) (hq : 0 < q) :
    ResidueLaw (range q) (scatter K H V σ w q R) K H V σ w q := by
  let S := (range H) ×ˢ V
  let U := fun x : ℕ × ℕ => slot K σ w q x.1 x.2
  intro g
  have h (j : ℕ) : g (scatter K H V σ w q R j) =
      g 0 + ∑ x ∈ S, if R x = j then g (U x) - g 0 else 0 := by
    unfold scatter
    by_cases h : ∃ y ∈ S, R y = j
    · obtain ⟨y,hy,rfl⟩ := h
      have hne : ∀ x ∈ S, x ≠ y → R x ≠ R y := fun x hx hxy e => hxy (hi hx hy e)
      rw [sum_eq_single_of_mem y hy (fun x hx hxy => ite_eq_right (hne x hx hxy)),
        sum_eq_single_of_mem y hy (fun x hx hxy => ite_eq_right (hne x hx hxy))]
      simp [U]
    · have hne : ∀ x ∈ S, R x ≠ j := fun x hx e => h ⟨x,hx,e⟩
      rw [sum_eq_zero (fun x hx => ite_eq_right (hne x hx)),
        sum_eq_zero (fun x hx => ite_eq_right (hne x hx)), add_zero]
  rw [funext h]
  have ht : (range q).Nonempty := ⟨0,mem_range.mpr hq⟩
  rw [avg, sum_add_distrib, mul_add, show (↑(range q).card : ℝ)⁻¹ * ∑ _i ∈ range q, g 0 =
    g 0 from av_const ht _, card_range, sum_comm]
  congr 2
  conv_rhs => rw [← sum_product']
  apply sum_congr rfl; intro x hx
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (hin x hx))]

end PrimeLambert
