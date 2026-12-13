module

public import PrimePairs.Factors

@[expose] public section
noncomputable section
namespace PrimePairs.Network
open Finset
open scoped Classical
open PrimeProducts (outside)

variable {α β : Type} [Fintype α] [Fintype β] {K H D Y N M L R n Y' : ℕ}
    {G bad C : Finset ℕ} {E : Set ℕ}
    {T : α × β → Finset ℕ} {s : Network α β K H (base D G)}
    {a : β → ℕ} {m : α × β → ℕ} {x : α × β → Bool}
    (hf : s.Fit n a m) (hs : Sample s T bad C x n N L)
    (hg : primeSet G) (hc : Chosen (M:=M) s T Y bad C)
include hf hs hg hc

theorem Sample.ordinary (h : Graph E) (hG : G.card ≤ 1)
    (hd : 0 < D) (hD : D+H ≤ 2^L) (hl : 2*L+1 ≤ H)
    (i : Pos α β K H) (hi : ¬(i.2.val = 0 ∧ x i.1 = true)) :
    count E (arg m i) ≤ H^2 := by
  let u := smallCenter D G + i.2.val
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
  exact (h.upper (arg_pos _ _).ne').trans (Nat.pow_le_pow_left (hw.trans (by omega)) _)

theorem Sample.signal (h : Graph E) (hm : Marks E G D Y Y' M R T bad)
    (hr : 16*(H+1) ≤ R) (hy : N^2 ≤ Y') (hl : L ≤ H)
    (i : Pos α β K H) (hi : i.2.val = 0) (hx : x i.1 = true) :
    M ≤ count E (arg m i) ∧ count E (arg m i) ≤ M+M/16+H^2 := by
  have sub (p) (hp : p ∈ (arg m i).primeFactors \ (G ∪ T i.1)) :
      p ∈ outside (s.modulus C) (n+s.atPos i) ∧
      (neighbors E (G ∪ T i.1) p).card ≤ M/R := by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primeFactors ht
    have gn : p ∉ G := fun hh => hn (mem_union_left _ hh)
    have tn : p ∉ T i.1 := fun hh => hn (mem_union_right _ hh)
    rcases hs.classify hf hg hc ht with r|r|r|r
    · rw [hi,add_zero,smallCenter,(hg.sub (filter_subset _ _)).dvd pr] at r
      exact (gn (mem_filter.mp r).1).elim
    · exact (gn r).elim
    · exact (tn r.2.2).elim
    have hle := (Nat.le_of_dvd (arg_pos _ _) (Nat.mem_primeFactors.mp ht).2.1).trans
      ((hs.bound hf i).trans hy)
    exact ⟨r.1,hm.control i.1 p (mem_free.mpr ⟨⟨hle,pr⟩,r.2.1,gn⟩) r.2.2 tn⟩
  obtain ⟨hlo,hup⟩ := h.approx (arg_pos _ _).ne' (hs.forced hf hg hc hi hx)
    ((card_le_card (fun {_} hp => (sub _ hp).1)).trans (hs.few i)) (fun p hp => (sub p hp).2)
  obtain ⟨hw,hw'⟩ := hm.weight_on i.1
  have he : M/R + L*(M/R) ≤ M/16 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
    rw [show (M/R + L*(M/R))*16 = M/R * (16*(L+1)) by ring]
    exact (Nat.mul_le_mul_left _ (show 16*(L+1) ≤ R by omega)).trans (by rw [mul_comm];exact Nat.mul_div_le ..)
  have := Nat.pow_le_pow_left hl 2
  exact ⟨hw.trans hlo,by omega⟩

end PrimePairs.Network
