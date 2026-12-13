module

public import PrimePairs.Expansion

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

def Graph (E : Set ℕ) : Prop :=
  ∀ m ∈ E, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p*q

def supported (E : Set ℕ) (V : Finset ℕ) :=
  ((V ×ˢ V).image (fun x => x.1*x.2)).filter (· ∈ E)

def neighbors (E : Set ℕ) (V : Finset ℕ) (p : ℕ) := V.filter fun q => p*q ∈ E

def weight (E : Set ℕ) (V : Finset ℕ) := (supported E V).card

variable {E : Set ℕ} {U V X : Finset ℕ} {n p q : ℕ}

theorem Graph.omega (h : Graph E) (n : ℕ) (hn : n ∈ E) : n.primeFactors.card ≤ 2 := by
  obtain ⟨p,q,hp,hq,he,rfl⟩ := h n hn
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors,singleton_union,
    card_pair he]

theorem weight_bound (E : Set ℕ) (V : Finset ℕ) : weight E V ≤ V.card^2 := by
  unfold weight supported
  exact (card_filter_le _ _).trans (card_image_le.trans_eq (by rw [card_product,sq]))

theorem mem_supported (hp : p ∈ V) (hq : q ∈ V) (he : p*q ∈ E) : p*q ∈ supported E V :=
  mem_filter.mpr ⟨mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩,he⟩

theorem support_mono (E : Set ℕ) (h : U ⊆ V) : supported E U ⊆ supported E V := by
  intro m hm
  obtain ⟨ht,he⟩ := mem_filter.mp hm
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  exact mem_supported (h hp) (h hq) he

theorem weight_mono (E : Set ℕ) (h : U ⊆ V) : weight E U ≤ weight E V :=
  card_le_card (support_mono E h)

theorem Graph.on_factors (h : Graph E) (hn : n ≠ 0) :
    hits E n = supported E n.primeFactors := by
  ext m
  rw [mem_hits hn]
  constructor
  · rintro ⟨hd,he⟩
    obtain ⟨p,q,hp,hq,_,rfl⟩ := h m he
    exact mem_supported (Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right ..).trans hd,hn⟩)
      (Nat.mem_primeFactors.mpr ⟨hq,(dvd_mul_left ..).trans hd,hn⟩) he
  intro hm
  obtain ⟨ht,he⟩ := mem_filter.mp hm
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  obtain ⟨pp,hdp,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨pq,hdq,_⟩ := Nat.mem_primeFactors.mp hq
  have hne : p ≠ q := by
    intro e
    subst q
    obtain ⟨r,s,pr,ps,hrs,hx⟩ := h (p*p) he
    have hd : ∀ t : ℕ, t.Prime → t ∣ p*p → t=p := fun t ht hdiv =>
      (Nat.prime_dvd_prime_iff_eq ht pp).mp ((ht.dvd_mul.mp hdiv).elim id id)
    exact hrs ((hd r pr (hx.symm ▸ dvd_mul_right ..)).trans
      (hd s ps (hx.symm ▸ dvd_mul_left ..)).symm)
  exact ⟨((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd hdp hdq,he⟩

theorem Graph.upper (h : Graph E) (hn : n ≠ 0) : count E n ≤ n.primeFactors.card^2 := by
  rw [count,h.on_factors hn]
  exact weight_bound E _

theorem add_weight (E : Set ℕ) (V X : Finset ℕ) :
    weight E (V ∪ X) ≤ weight E V + X.card^2 + ∑ p ∈ X, (neighbors E V p).card := by
  let t := fun p => (neighbors E V p).image (p * ·)
  have hs : supported E (V ∪ X) ⊆ (supported E V ∪ supported E X) ∪ X.biUnion t := by
    intro m hm
    obtain ⟨ha,he⟩ := mem_filter.mp hm
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ha
    have hh (p q) (hp : p ∈ X) (hq : q ∈ V) (he : p*q ∈ E) : p*q ∈ X.biUnion t :=
      mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,he⟩,rfl⟩⟩
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
    · exact mem_union_left _ (mem_union_left _ (mem_supported hp hq he))
    · exact mem_union_right _ (by change p*q ∈ _;rw [mul_comm];exact hh _ _ hq hp ((Nat.mul_comm p q) ▸ he))
    · exact mem_union_right _ (hh _ _ hp hq he)
    · exact mem_union_left _ (mem_union_right _ (mem_supported hp hq he))
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · exact (card_union_le ..).trans (Nat.add_le_add_left (weight_bound E X) _)
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem Graph.approx (h : Graph E) (hn : n ≠ 0) (hv : V ⊆ n.primeFactors)
    {L T : ℕ} (hx : (n.primeFactors \ V).card ≤ L)
    (ht : ∀ p ∈ n.primeFactors \ V, (neighbors E V p).card ≤ T) :
    weight E V ≤ count E n ∧ count E n ≤ weight E V + L^2 + L*T := by
  have he : count E n = weight E n.primeFactors := by rw [count,h.on_factors hn];rfl
  rw [he]
  refine ⟨weight_mono E hv,?_⟩
  have hb := add_weight E V (n.primeFactors \ V)
  rw [union_sdiff_of_subset hv] at hb
  exact hb.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.pow_le_pow_left hx _) _)
    ((sum_le_card_nsmul _ _ T ht).trans (by rw [smul_eq_mul];exact Nat.mul_le_mul_right _ hx)))

end PrimePairs
