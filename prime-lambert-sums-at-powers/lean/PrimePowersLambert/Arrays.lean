module

public import PrimePowersLambert.Residues

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def projection (k : ℕ) (t : ℕ × ℕ × ℤ) : ℤ :=
  if k=0 then t.1 else (k:ℤ)*t.1-t.2.1

def balanced (k : ℕ) (S : Finset (ℕ × ℕ × ℤ)) : Prop :=
  ∀ f : ℤ → ℝ, ∑ t ∈ S, (t.2.2:ℝ) * f (projection k t) = 0

def uniqueDigits (L k : ℕ) (S : Finset (ℕ × ℕ × ℤ)) : Prop :=
  (∀ t ∈ S, 0 ≤ projection k t ∧ projection k t < L) ∧
  Set.InjOn (projection k) (S : Set (ℕ × ℕ × ℤ))

def join (A : ℕ) (z : (ℕ × ℕ × ℤ) × (ℕ × ℕ × ℤ)) : ℕ × ℕ × ℤ :=
  (z.1.1+A*z.2.1, z.1.2.1+A*z.2.2.1, z.1.2.2*z.2.2.2)

def product (A : ℕ) (S T : Finset (ℕ × ℕ × ℤ)) := (S ×ˢ T).image (join A)

theorem join_proj (k A : ℕ) (i j : ℕ × ℕ × ℤ) :
    projection k (join A (i,j)) = projection k i + A * projection k j := by
  unfold projection join
  split <;> push_cast <;> ring

theorem radix (A B k : ℕ) (S T : Finset (ℕ × ℕ × ℤ))
    (hs : uniqueDigits A k S) (ht : uniqueDigits B k T) :
    Set.InjOn (fun z => projection k (join A z)) ((S ×ˢ T : Finset _) : Set _) := by
  rintro ⟨i,j⟩ hij ⟨u,v⟩ huv he
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  change i ∈ S at hi
  change u ∈ S at hu
  simp only [join_proj] at he
  obtain ⟨h₁,h₂⟩ := hs.1 i hi
  obtain ⟨h₃,h₄⟩ := hs.1 u hu
  have hx := congrArg (fun x : ℤ => x % A) he
  simp only [Int.add_mul_emod_self_left,Int.emod_eq_of_lt h₁ h₂,Int.emod_eq_of_lt h₃ h₄] at hx
  have hy := mul_left_cancel₀ (by omega : (A:ℤ) ≠ 0) (add_left_cancel (hx ▸ he :
    projection k u + A*projection k j = projection k u + A*projection k v))
  exact Prod.ext (hs.2 hi hu hx) (ht.2 hj hv hy)

theorem join_inj (A B : ℕ) (S T : Finset (ℕ × ℕ × ℤ))
    (hs : uniqueDigits A 0 S) (ht : uniqueDigits B 0 T) :
    Set.InjOn (join A) ((S ×ˢ T : Finset _) : Set _) :=
  fun _ hx _ hy h => radix A B 0 S T hs ht hx hy (congrArg (projection 0) h)

theorem radix_digits (A B k : ℕ) (S T : Finset (ℕ × ℕ × ℤ))
    (hs : uniqueDigits A k S) (ht : uniqueDigits B k T) :
    uniqueDigits (A*B) k (product A S T) := by
  constructor
  · intro t h
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨h₁,h₂⟩ := hs.1 i hi
    obtain ⟨h₃,h₄⟩ := ht.1 j hj
    rw [join_proj,Nat.cast_mul]
    have h : projection k j + 1 ≤ B := by omega
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg A)]⟩
  intro u hu v hv h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact congrArg (join A) (radix A B k S T hs ht hi hj h)

theorem radix_balance (A B k : ℕ) (S T : Finset (ℕ × ℕ × ℤ))
    (hs : uniqueDigits A 0 S) (ht : uniqueDigits B 0 T)
    (h : balanced k S ∨ balanced k T) : balanced k (product A S T) := by
  intro f
  rw [product,sum_image (join_inj A B S T hs ht)]
  rcases h with h|h
  · rw [sum_product_right]
    apply sum_eq_zero;intro j _
    have he := h (fun x => f (x+A*projection k j))
    simp only [join_proj]
    calc
      _ = (j.2.2:ℝ) * ∑ i ∈ S, (i.2.2:ℝ) * f (projection k i + A * projection k j) := by
        rw [mul_sum];apply sum_congr rfl
        intro i _;simp only [join,Int.cast_mul];ring
      _ = 0 := by rw [he,mul_zero]
  rw [sum_product]
  apply sum_eq_zero;intro i _
  have he := h (fun x => f (projection k i + A*x))
  simp only [join_proj]
  calc
    _ = (i.2.2:ℝ) * ∑ j ∈ T, (j.2.2:ℝ) * f (projection k i + A * projection k j) := by
      rw [mul_sum];apply sum_congr rfl
      intro j _;simp only [join,Int.cast_mul];ring
    _ = 0 := by rw [he,mul_zero]

end PrimePowersLambert
