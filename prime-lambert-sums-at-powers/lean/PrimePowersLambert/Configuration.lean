module

public import PrimePowersLambert.Blocks

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def bounded (K : ℕ) (S : Finset (ℕ × ℕ × ℤ)) : Prop :=
  ∀ i ∈ S, i.2.1 ≤ K*i.1 ∧ |i.2.2| = 1

theorem bounded_product (A K : ℕ) (S T : Finset (ℕ × ℕ × ℤ))
    (hs : bounded K S) (ht : bounded K T) : bounded K (product A S T) := by
  intro u hu
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hu
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨h₁,h₂⟩ := hs i hi
  obtain ⟨h₃,h₄⟩ := ht j hj
  simp only [join,abs_mul,h₂,h₄,mul_one,and_true]
  rw [mul_add,mul_left_comm K A]
  exact Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₃)

theorem size (A B : ℕ) (S T : Finset (ℕ × ℕ × ℤ)) (hs : uniqueDigits A 0 S)
    (ht : uniqueDigits B 0 T) : (product A S T).card = S.card * T.card := by
  rw [product,card_image_of_injOn (join_inj A B S T hs ht),card_product]

theorem assembly (g L C : ℕ) (hC : 10*(L+1) ≤ C) :
    ∃ S : Finset (ℕ × ℕ × ℤ), S.card = 12^g ∧ bounded (4*g) S ∧
      (∀ k, 0 < k → k ≤ 4*g → balanced k S) ∧
      ∀ k, k ≤ L → (k=0 ∨ 4*g < k) → uniqueDigits (C^(2*g)) k S := by
  induction g with
  | zero =>
    refine ⟨{(0,0,1)},by simp,by simp [bounded],by intros;omega,?_⟩
    intro k _ _
    simp [uniqueDigits,projection,Set.InjOn]
  | succ g ih =>
    obtain ⟨S,h₁,h₂,h₃,h₄⟩ := ih
    let l := 4*g
    let T := product C (six l) (two l)
    have hu := six_digits l C 0 (by omega) (.inl rfl)
    have hv := two_digits l C 0 (by omega) (.inl rfl)
    have ht : ∀ k, k ≤ L → (k=0 ∨ l+4 < k) → uniqueDigits (C*C) k T :=
      fun k hk h => radix_digits C C k _ _ (six_digits l C k (by omega) h) (two_digits l C k (by omega) h)
    have ht₀ := ht 0 (by omega) (.inl rfl)
    have hs₀ := h₄ 0 (by omega) (.inl rfl)
    refine ⟨product (C^(2*g)) S T,?_,?_,?_,?_⟩
    · rw [size _ _ _ _ hs₀ ht₀,h₁,show T.card = 6*2 by
        rw [show T=product C (six l) (two l) from rfl,size _ _ _ _ hu hv];simp [six,two],
        pow_succ]
    · rw [Nat.mul_succ]
      refine bounded_product _ _ _ _ ?_ (bounded_product _ _ _ _ ?_ ?_)
      · intro i hi
        exact ⟨(h₂ i hi).1.trans (Nat.mul_le_mul_right _ (by omega)),(h₂ i hi).2⟩
      · unfold bounded six l
        simp [mul_comm (4*g+4)]
        omega
      unfold bounded two l
      simp
      omega
    · intro k hk h
      apply radix_balance _ _ k _ _ hs₀ ht₀
      rcases le_or_gt k l with hl|hl
      · exact .inl (h₃ k hk hl)
      exact .inr (radix_balance _ _ k _ _ hu hv (early l k hl (by unfold l;omega)))
    intro k hk h
    rw [Nat.mul_succ,pow_add,sq]
    exact radix_digits _ _ k _ _ (h₄ k hk (by omega)) (ht k hk (by unfold l;omega))

theorem configuration (g L C : ℕ) (hg : 0 < g) (hC : 10*(L+1) ≤ C) :
    ∃ S : Finset (ℕ × ℕ × ℤ), S.card = 12^g ∧ bounded (4*g) S ∧
      (∑ i ∈ S, i.2.2) = 0 ∧
      (∀ k, 0 < k → k ≤ 4*g → balanced k S) ∧
      ∀ k, k ≤ L → (k=0 ∨ 4*g < k) → uniqueDigits (C^(2*g)) k S := by
  obtain ⟨S,h₁,h₂,h₃,h₄⟩ := assembly g L C hC
  refine ⟨S,h₁,h₂,?_,h₃,h₄⟩
  have h := h₃ 1 (by decide) (by omega) (fun _ => 1)
  simp only [mul_one] at h
  exact_mod_cast h

end PrimePowersLambert
