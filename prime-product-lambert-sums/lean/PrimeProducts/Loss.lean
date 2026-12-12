module

public import PrimeProducts.Primes

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

theorem allocate (K e : ℕ) (S : Finset ℕ) (h : K*e ≤ S.card) :
    ∃ f : ℕ → ℕ, (∀ p, f p ≤ K) ∧
      ∀ k, 0 < k → k ≤ K → (S.filter fun p => f p = k).card = e := by
  induction K generalizing S with
  | zero => exact ⟨fun _ => 0,fun _ => le_rfl,fun _ _ _ => by omega⟩
  | succ K ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show e ≤ S.card by omega)
    obtain ⟨f,hf,he⟩ := ih (S \ T) (by rw [card_sdiff_of_subset ht];omega)
    let g := fun p => if p ∈ T then K+1 else f p
    refine ⟨g,fun p => by unfold g; split <;> have := hf p <;> omega,?_⟩
    intro k hk hK
    rcases hK.eq_or_lt with rfl|hlt
    · have : (S.filter fun p => g p = K+1) = T := by
        ext p
        have := hf p
        by_cases hp : p ∈ T
        · simp [g,hp,ht hp]
        simp [g,hp,show f p ≠ K+1 by omega]
      rwa [this]
    have : (S.filter fun p => g p = k) = (S \ T).filter fun p => f p = k := by
      ext p
      by_cases hp : p ∈ T <;> simp [g,hp,hlt.ne']
    rw [this,he k hk (by omega)]

theorem choose_loss (q K J M : ℕ) (hq : q ≠ 0) (h : rough J q) (hk : K ≤ J)
    (hm : M ≤ q.primeFactors.card) (he : K*(q.primeFactors.card-M) ≤ M) :
    ∃ t : ℕ, ∀ m : ℕ, m ≡ t [MOD q] → ∀ k : ℕ, 0 < k → k ≤ J →
      (k ≤ K → (q*(m+k)).primeFactors.card = (m+k).primeFactors.card + M) ∧
      (K < k → ∀ p : ℕ, p.Prime → p ∣ q → ¬p ∣ m+k) := by
  obtain ⟨f,hf,hc⟩ := allocate K _ q.primeFactors (he.trans hm)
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
    have hi : q.primeFactors ∩ (m+k).primeFactors =
        q.primeFactors.filter fun p => f p = k := by
      ext p
      rw [mem_inter,mem_filter]
      exact and_congr_right fun h' => by simp [Nat.mem_primeFactors,hp p h',iff' p h',hk'.ne']
    have hu := card_union_add_card_inter q.primeFactors (m+k).primeFactors
    rw [hi,hc k hk' hK] at hu
    rw [Nat.primeFactors_mul hq (by omega)]
    omega
  intro hl p hp' hd hd'
  have := (iff' p (Nat.mem_primeFactors.mpr ⟨hp',hd,hq⟩)).mp hd'
  exact hl.not_ge (this ▸ hf p)

end PrimeProducts
