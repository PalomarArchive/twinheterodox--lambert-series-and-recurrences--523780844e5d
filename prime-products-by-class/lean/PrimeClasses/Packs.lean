module

public import PrimeClasses.Avoid

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {C : ι → Set ℕ}

def primesOnly (C : ι → Set ℕ) := ∀ i, ∀ p ∈ C i, Nat.Prime p

theorem combine (sep : separated C) (hp : primesOnly C) (E : ι → Finset ℕ)
    (he : ∀ i, ∀ p ∈ E i, p ∈ C i) :
    layer C (fun i => (E i).card) (assemble E) ∧
    (assemble E).primeFactors = univ.biUnion E := by
  have hv : (assemble E).primeFactors = univ.biUnion E := by
    apply Nat.primeFactors_prod
    intro p h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact hp i p (he i p hi)
  refine ⟨⟨?_,?_,?_⟩,hv⟩
  · have h := Nat.squarefree_prod_primeFactors (assemble E)
    rwa [hv] at h
  · rw [hv]
    intro p h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact ⟨i,he i p hi⟩
  funext i
  unfold counts
  congr 1
  ext p
  rw [factors,hv,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨⟨l,_,hl⟩,hi⟩
    exact sep l i p (he l p hl) hi ▸ hl
  exact fun h => ⟨⟨i,mem_univ _,h⟩,he i p h⟩

theorem realize (sep : separated C) (hp : primesOnly C) (hi : ∀ i, (C i).Infinite)
    (j : ι → ℕ) : ∃ m, layer C j m := by
  choose E he hc using fun i => (hi i).exists_subset_card_eq (j i)
  have h := (combine sep hp E (fun i _ h => he i h)).1
  rw [show (fun i => (E i).card) = j from funext hc] at h
  exact ⟨_,h⟩

def pool (C : ι → Set ℕ) (D P : ℕ) (i : ι) := (Ioc D P).filter (fun p => p ∈ C i)

theorem pack_one {α : Type} [Fintype α] (G : Finset ℕ) (M : ℕ) (f : α → ℕ)
    (hf : ∀ t, f t ≤ M) (h : Fintype.card α*M ≤ G.card) :
    ∃ E : α → Finset ℕ, (∀ t, E t ⊆ G ∧ (E t).card = f t) ∧
      ∀ t s p, p ∈ E t → p ∈ E s → t=s := by
  have h' : Fintype.card (α × Fin M) ≤ Fintype.card G := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h'
  let u := fun t (k : Fin (f t)) => (e (t,Fin.castLE (hf t) k)).val
  refine ⟨fun t => univ.image (u t),?_,?_⟩
  · intro t
    constructor
    · intro p hmem
      obtain ⟨k,_,rfl⟩ := mem_image.mp hmem
      exact (e _).property
    have hu : Function.Injective (u t) := by
      intro k l he
      have he' := e.injective (Subtype.ext he)
      exact Fin.ext (congrArg (fun z : α × Fin M => z.2.val) he')
    rw [card_image_of_injective _ hu,card_univ,Fintype.card_fin]
  intro t s p h₁ h₂
  obtain ⟨k,_,rfl⟩ := mem_image.mp h₁
  obtain ⟨l,_,he⟩ := mem_image.mp h₂
  exact congrArg Prod.fst (e.injective (Subtype.ext he.symm))

structure Pack (C : ι → Set ℕ) (D P M r : ℕ) (f : ι → ℕ) : Prop where
  pos : 0 < r
  size : r ≤ P^(Fintype.card ι*M)
  cnt : counts C r = f
  spec : ∀ p : ℕ, p.Prime → p ∣ r → D < p ∧ p ≤ P ∧ ∃ i, p ∈ C i ∧ 0 < f i

theorem packs {α : Type} [Fintype α] (sep : separated C) (hp : primesOnly C)
    (D P M : ℕ) (f : α → ι → ℕ) (hf : ∀ t i, f t i ≤ M) (hP : 0 < P)
    (h : ∀ i, (∃ t, 0 < f t i) → Fintype.card α*M ≤ (pool C D P i).card) :
    ∃ R : α → ℕ, Pairwise (Function.onFun Nat.Coprime R) ∧ ∀ t, Pack C D P M (R t) (f t) := by
  have aux (i) : ∃ E : α → Finset ℕ, (∀ t, E t ⊆ pool C D P i ∧ (E t).card = f t i) ∧
      ∀ t s p, p ∈ E t → p ∈ E s → t=s := by
    by_cases hi : ∃ t, 0 < f t i
    · exact pack_one _ M _ (fun t => hf t i) (h i hi)
    push Not at hi
    exact ⟨fun _ => ∅,by simp [fun t => Nat.eq_zero_of_le_zero (hi t)],by simp⟩
  choose E he hs using aux
  let Y := fun t => fun i => E i t
  let R := fun t => assemble (Y t)
  have hl (t) := combine sep hp (Y t) (fun i _ hx => (mem_filter.mp ((he i t).1 hx)).2)
  have hv (t) (p : ℕ) (pp : p.Prime) (hd : p ∣ R t) : ∃ i, p ∈ E i t := by
    have hw := Nat.mem_primeFactors.mpr ⟨pp,hd,(hl t).1.1.ne_zero⟩
    rw [(hl t).2] at hw
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
    exact ⟨i,hi⟩
  refine ⟨R,?_,?_⟩
  · intro t s hn
    apply Nat.coprime_of_dvd'
    intro p pp h₁ h₂
    obtain ⟨i,hi⟩ := hv t p pp h₁
    obtain ⟨j,hj⟩ := hv s p pp h₂
    have hij := sep i j p (mem_filter.mp ((he i t).1 hi)).2 (mem_filter.mp ((he j s).1 hj)).2
    subst j
    exact (hn (hs i t s p hi hj)).elim
  intro t
  refine ⟨Nat.pos_of_ne_zero (hl t).1.1.ne_zero,?_,(hl t).1.2.2.trans (funext fun i => (he i t).2),?_⟩
  · calc
      _ ≤ ∏ _p ∈ univ.biUnion (Y t), P := by
        apply prod_le_prod
        intro p hx
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
        exact (mem_Ioc.mp (mem_filter.mp ((he i t).1 hi)).1).2
      _ ≤ _ := by
        rw [prod_const]
        apply Nat.pow_le_pow_right hP
        exact card_biUnion_le_card_mul _ _ _ fun i _ => (he i t).2.le.trans (hf t i)
  intro p pp hd
  obtain ⟨i,hi⟩ := hv t p pp hd
  obtain ⟨ha,hb⟩ := mem_filter.mp ((he i t).1 hi)
  exact ⟨(mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2,i,hb,(he i t).2 ▸ card_pos.mpr ⟨p,hi⟩⟩

end PrimeClasses
