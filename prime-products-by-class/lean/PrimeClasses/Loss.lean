module

public import PrimeClasses.Isolation

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset

open PrimeProducts (allocate rough)
open scoped Classical
variable {ι : Type} {C : ι → Set ℕ}

theorem choose_loss (sep : separated C) (q K J : ℕ) (M : ι → ℕ)
    (hq : q ≠ 0) (h : rough J q) (hk : K ≤ J)
    (he : ∀ i, M i ≤ counts C q i ∧ K*(counts C q i-M i) ≤ M i) :
    ∃ t : ℕ, ∀ m : ℕ, m ≡ t [MOD q] → ∀ k : ℕ, 0 < k → k ≤ J →
      (k ≤ K → counts C (q*(m+k)) = counts C (m+k) + M) ∧
      (K < k → ∀ p : ℕ, p.Prime → p ∣ q → ¬p ∣ m+k) := by
  choose g hg hc using fun i => allocate K _ (factors C q i) ((he i).2.trans (he i).1)
  let f := fun p => if h' : ∃ i, p ∈ C i then g h'.choose p else 0
  have hf (p) : f p ≤ K := by
    unfold f
    split
    · exact hg _ _
    exact Nat.zero_le _
  have same (p) (i) (hp : p ∈ C i) : f p = g i p := by
    have hh : ∃ j, p ∈ C j := ⟨i,hp⟩
    rw [show f p = _ from dite_eq_left hh,sep _ _ _ hh.choose_spec hp]
  have hp : ∀ p ∈ q.primeFactors, Nat.Prime p := fun _ h' => Nat.prime_of_mem_primeFactors h'
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset (fun p => p - f p) id q.primeFactors
    (fun p h' => (hp p h').ne_zero)
    (fun p h₁ r h₂ hn => (Nat.coprime_primes (hp p h₁) (hp r h₂)).mpr hn)
  refine ⟨t,?_⟩
  intro m hx k hk' hj
  have iff' (p : ℕ) (h' : p ∈ q.primeFactors) : p ∣ m+k ↔ f p = k := by
    have hd := Nat.dvd_of_mem_primeFactors h'
    have hlt := h p (hp p h') hd
    have hv := hf p
    have hv' : m ≡ p - f p [MOD p] := (hx.of_dvd hd).trans (ht p h')
    have hz : m+f p ≡ 0 [MOD p] := by
      have hh := hv'.add_right (f p)
      rw [Nat.sub_add_cancel (by omega : f p ≤ p)] at hh
      exact hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
    constructor
    · intro hd'
      exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl m)
        (hz.trans (Nat.modEq_zero_iff_dvd.mpr hd').symm)).eq_of_lt_of_lt (by omega) (by omega)
    exact fun heq => heq ▸ Nat.modEq_zero_iff_dvd.mp hz
  constructor
  · intro hK
    funext i
    have hi : factors C q i ∩ factors C (m+k) i =
        (factors C q i).filter fun p => g i p = k := by
      ext p
      rw [mem_inter,mem_filter (p:=fun p => g i p = k)]
      apply and_congr_right
      intro h'
      obtain ⟨hd,hc'⟩ := mem_filter.mp h'
      rw [← same p i hc',← iff' p hd]
      simp [factors,Nat.mem_primeFactors,hp p hd,hc',hk'.ne']
    have hu := card_union_add_card_inter (factors C q i) (factors C (m+k) i)
    rw [hi,hc i k hk' hK] at hu
    have hle := (he i).1
    unfold counts factors at *
    rw [Nat.primeFactors_mul hq (by omega),filter_union,Pi.add_apply]
    omega
  intro hl p hp' hd hd'
  have := (iff' p (Nat.mem_primeFactors.mpr ⟨hp',hd,hq⟩)).mp hd'
  exact hl.not_ge (this ▸ hf p)

end PrimeClasses
