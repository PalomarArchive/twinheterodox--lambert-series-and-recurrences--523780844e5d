module

public import SignedPairs.Products
public import PrimeWords.Budget

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords

def Bounded (f : ℕ → ℤ) (C : ℕ) := ∀ n, |f n| ≤ C

variable {f : ℕ → ℤ} {C : ℕ}

theorem norm_sum {I : Type} (S : Finset I) (g : I → ℤ)
    (hc : ∀ i ∈ S, |g i| ≤ C) :
    |∑ i ∈ S, g i| ≤ ((#S*C:ℕ):ℤ) := by
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hc).trans (by simp))

theorem Supported.bound (hf : Supported f) (hc : Bounded f C) (y : ℕ) :
    |contribution f y| ≤ (((#y.primeFactors+1)^2*C:ℕ):ℤ) := by
  classical
  let V := y.divisors.filter (fun x => f x ≠ 0)
  let T := insert 1 y.primeFactors
  have hv : contribution f y = ∑ x ∈ V, f x :=
    (sum_subset (filter_subset _ _) (fun i hi hm => by
      by_contra hh
      exact hm (mem_filter.mpr ⟨hi,hh⟩))).symm
  have cover : V ⊆ (T ×ˢ T).image (fun z => z.1*z.2) := by
    intro n hn
    obtain ⟨hy,ht⟩ := mem_filter.mp hn
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hy
    have ok (p) (hp : Nat.Prime p) (hh : p ∣ n) : p ∈ T :=
      mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp,hh.trans hd,hne⟩)
    rcases hf n ht with hp|⟨p,q,hp,hq,rfl⟩
    · exact mem_image.mpr ⟨(n,1),mem_product.mpr ⟨ok _ hp (dvd_refl _),mem_insert_self ..⟩,
        Nat.mul_one _⟩
    exact mem_image.mpr ⟨(p,q),mem_product.mpr
      ⟨ok _ hp (dvd_mul_right ..),ok _ hq (dvd_mul_left ..)⟩,rfl⟩
  have size : #V ≤ (#y.primeFactors+1)^2 := by
    apply (card_le_card cover).trans
    apply card_image_le.trans
    rw [card_product,← sq]
    exact Nat.pow_le_pow_left (card_insert_le ..) 2
  rw [hv]
  exact (norm_sum V f (fun i _ => hc i)).trans
    (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ size))

def Mild (f : ℕ → ℤ) (m Y A : ℕ) :=
  ∀ p : ℕ, p.Prime → Y < p → |∑ q ∈ m.primeFactors, f (q*p)| ≤ A

theorem Mild.cross_bound {m Y A r : ℕ} (hm : Mild f m Y A) (hr : Beyond Y r) :
    |cross f m r| ≤ ((#r.primeFactors*A:ℕ):ℤ) := by
  rw [cross,sum_comm]
  exact norm_sum _ _ fun p hp => hm p (Nat.prime_of_mem_primeFactors hp) (hr.2 p hp)

theorem mild_of_size (hc : Bounded f C) (m Y A : ℕ) (h : #m.primeFactors*C ≤ A) :
    Mild f m Y A := by
  intro p _ _
  exact (norm_sum _ _ (fun _ _ => hc _)).trans (Int.ofNat_le.mpr h)

theorem Supported.error (hf : Supported f) (hc : Bounded f C)
    {m Y A r : ℕ} (hp : 0 < m) (hm : Mild f m Y A) (hr : Beyond Y r)
    (co : m.Coprime r) :
    |contribution f (m*r) - contribution f m| ≤
      (((#r.primeFactors+1)^2*C + #r.primeFactors*A : ℕ):ℤ) := by
  rw [hf.product hp hr.1 co,add_assoc,add_sub_cancel_left,Nat.cast_add]
  exact (abs_add_le ..).trans (add_le_add (hf.bound hc _) (hm.cross_bound hr))

end SignedPairs
