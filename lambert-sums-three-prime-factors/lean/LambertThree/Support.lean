module

public import LambertThree.Three

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

variable {E : Set ℕ} {V U : Finset ℕ} {x n : ℕ}

def triples (V : Finset ℕ) :=
  let W := insert 1 V
  (W ×ˢ W ×ˢ W).image (fun t => t.1*t.2.1*t.2.2)

def edges (E : Set ℕ) (V : Finset ℕ) :=
  (triples V).filter fun x => x ∈ E ∧ x.primeFactors ⊆ V

def cost (E : Set ℕ) (V : Finset ℕ) := (edges E V).card

theorem cost_bound (E : Set ℕ) (V : Finset ℕ) : cost E V ≤ (V.card+1)^3 := by
  refine (card_filter_le (triples V) _).trans (card_image_le.trans ?_)
  rw [card_product,card_product,← mul_assoc,← sq,← pow_succ]
  exact Nat.pow_le_pow_left (card_insert_le ..) _

theorem triple_of_list {l : List ℕ} (hv : ∀ p ∈ l, p ∈ V) (hl : l.length ≤ 3) :
    l.prod ∈ triples V := by
  have h1 : (1:ℕ) ∈ insert 1 V := mem_insert_self ..
  have hm (p) (hp : p ∈ l) : p ∈ insert 1 V := mem_insert_of_mem (hv p hp)
  cases l with
  | nil => exact mem_image.mpr ⟨(1,1,1),mem_product.mpr ⟨h1,mem_product.mpr ⟨h1,h1⟩⟩,by simp⟩
  | cons a l =>
    have ha := hm a (by simp)
    cases l with
    | nil => exact mem_image.mpr ⟨(a,1,1),mem_product.mpr ⟨ha,mem_product.mpr ⟨h1,h1⟩⟩,by simp⟩
    | cons b l =>
      have hb := hm b (by simp)
      cases l with
      | nil => exact mem_image.mpr ⟨(a,b,1),mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,h1⟩⟩,by simp⟩
      | cons c l =>
        have hc := hm c (by simp)
        have he : l = [] := by rw [← List.length_eq_zero_iff];simp only [List.length_cons] at hl;omega
        subst l
        exact mem_image.mpr ⟨(a,b,c),mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,by simp [mul_assoc]⟩

theorem Rank.mem (h : Rank E) : x ∈ edges E V ↔ x ∈ E ∧ x.primeFactors ⊆ V := by
  refine ⟨fun hm => (mem_filter.mp hm).2,fun hx => mem_filter.mpr ⟨?_,hx⟩⟩
  obtain ⟨hp,hl⟩ := h x hx.1
  rw [← Nat.prod_primeFactorsList hp.ne']
  exact triple_of_list (fun p hmem => hx.2 (by rw [← Nat.toFinset_factors];exact List.mem_toFinset.mpr hmem)) hl

theorem Rank.mono (h : Rank E) (hu : U ⊆ V) : edges E U ⊆ edges E V := by
  intro x hx
  obtain ⟨hx',hs⟩ := h.mem.mp hx
  exact h.mem.mpr ⟨hx',hs.trans hu⟩

theorem Rank.upper (h : Rank E) (hn : n ≠ 0) (hu : n.primeFactors ⊆ V) :
    count E n ≤ cost E V := by
  apply card_le_card
  intro x hx
  obtain ⟨hd,he⟩ := (mem_hits hn).mp hx
  exact h.mem.mpr ⟨he,(Nat.primeFactors_mono hd hn).trans hu⟩

theorem cubes (hu : primeSet V) (hd : ∀ p ∈ V, p^3 ∣ n) :
    (∏ p ∈ V, p)^3 ∣ n := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert p V hp ih =>
    have hsub := hu.sub (subset_insert p V)
    have hc : p.Coprime (∏ q ∈ V, q) := Nat.coprime_prod_right_iff.mpr
      fun q hq => (Nat.coprime_primes (hu p (mem_insert_self ..)) (hsub q hq)).mpr
        (by rintro rfl;contradiction)
    rw [prod_insert hp,mul_pow]
    exact ((hc.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
      (hd p (mem_insert_self ..)) (ih hsub fun _ hm => hd _ (mem_insert_of_mem hm))

theorem lower (hn : n ≠ 0) (hu : primeSet V) (hd : ∀ p ∈ V, p^3 ∣ n) :
    cost E V ≤ count E n := by
  have hh := cubes hu hd
  have hp : ∀ p ∈ insert 1 V, p ∣ ∏ p ∈ V, p := by
    intro p hmem
    rcases mem_insert.mp hmem with rfl|hmem
    · exact one_dvd _
    exact dvd_prod_of_mem id hmem
  apply card_le_card
  intro x hx
  obtain ⟨ht,he,_⟩ := mem_filter.mp hx
  obtain ⟨⟨a,b,c⟩,hm,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hbc⟩ := mem_product.mp hm
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  rw [pow_succ,sq] at hh
  exact (mem_hits hn).mpr ⟨(Nat.mul_dvd_mul (Nat.mul_dvd_mul (hp _ ha) (hp _ hb)) (hp _ hc)).trans hh,he⟩

end LambertThree
