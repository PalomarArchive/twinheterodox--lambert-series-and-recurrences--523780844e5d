module

public import LambertThree.Factors

@[expose] public section
noncomputable section
namespace LambertThree.Frame
open PrimePairs Finset
open scoped Classical
open PrimeProducts (outside)

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {K H D Y N M L n Y' : ℕ}
    {G bad C : Finset ℕ} {E : Set ℕ}
    {T : (α × β) × γ → Finset ℕ} {s : Frame α β γ K H (modulusBase D G)}
    {c : γ → ℕ} {a : γ → β → ℕ} {m : (α × β) × γ → ℕ} {x : (α × β) × γ → Bool}
    (hf : s.Fit n c a m) (hs : Sample s T bad C x n N L)
    (hg : primeSet G) (hc : Chosen (M:=M) s T Y bad C)
include hf hs hg hc

theorem Sample.ordinary (h : Rank E) (hG : G.card ≤ 2)
    (hd : 0 < D) (hD : D^6+H ≤ 2^L) (hl : 2*L+3 ≤ H)
    (i : Pos α β γ K H) (hi : ¬(i.2.val = 0 ∧ x i.1 = true)) :
    count E (arg m i) ≤ H^3 := by
  let u := centerValue D G + i.2.val
  have hu := center_size hg hG hd
  have hp : 0 < u := by unfold u;omega
  have hu' := PrimeProducts.omega_bound u L hp (by unfold u;omega)
  let O := outside (s.modulus C) (n+s.atPos i)
  have sub : (arg m i).primeFactors ⊆ (u.primeFactors ∪ G) ∪ O := by
    intro p hm
    rcases hs.classify hf hg hc hm with r|r|r|r
    · exact mem_union_left _ (mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hm,r,hp.ne'⟩))
    · exact mem_union_left _ (mem_union_right _ r)
    · exact (hi ⟨r.1,r.2.1⟩).elim
    exact mem_union_right _ r.1
  have hw := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add hu' hG)) (hs.few i)))
  exact ((h.upper (arg_pos _ _).ne' (Subset.refl _)).trans (cost_bound ..)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem Sample.signal (h : Rank E) (hm : Marks E G D Y Y' M L T bad)
    (hy : N^2 ≤ Y') (i : Pos α β γ K H) (hi : i.2.val = 0) (hx : x i.1 = true) :
    M ≤ count E (arg m i) ∧ count E (arg m i) ≤ M+M/8 := by
  let X := (arg m i).primeFactors \ (G ∪ T i.1)
  have sub (p) (hp : p ∈ X) :
      p ∈ outside (s.modulus C) (n+s.atPos i) ∧ p ∈ free D Y' G \ bad := by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primeFactors ht
    have gn : p ∉ G := fun hh => hn (mem_union_left _ hh)
    have tn : p ∉ T i.1 := fun hh => hn (mem_union_right _ hh)
    rcases hs.classify hf hg hc ht with r|r|r|r
    · rw [hi,add_zero,centerValue] at r
      have hd := pr.dvd_of_dvd_pow r
      rw [smallCenter,(hg.sub (filter_subset _ _)).dvd pr] at hd
      exact (gn (mem_filter.mp hd).1).elim
    · exact (gn r).elim
    · exact (tn r.2.2).elim
    have hle := (Nat.le_of_dvd (arg_pos _ _) (Nat.mem_primeFactors.mp ht).2.1).trans
      ((hs.bound hf i).trans hy)
    exact ⟨r.1,mem_sdiff.mpr ⟨mem_free.mpr ⟨⟨hle,pr⟩,r.2.1,gn⟩,r.2.2⟩⟩
  have hX : X.card ≤ L := (card_le_card (fun {_} hp => (sub _ hp).1)).trans (hs.few i)
  have hp := hg.union ((free_primes _ _ _).sub (hm.privateSet i.1))
  refine ⟨(hm.weight_on i.1).trans (lower (arg_pos _ _).ne' hp (hs.forced hf hg hc hi hx)),?_⟩
  refine (h.upper (arg_pos _ _).ne' ?_).trans (hm.control i.1 X (fun _ ht => (sub _ ht).2) hX)
  rw [← union_assoc]
  intro p hpf
  by_cases hn : p ∈ G ∪ T i.1
  · exact mem_union_left _ hn
  exact mem_union_right _ (mem_sdiff.mpr ⟨hpf,hn⟩)

end LambertThree.Frame
