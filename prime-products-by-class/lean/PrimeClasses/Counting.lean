module

public import PrimeProducts.Expansion

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def separated (C : ι → Set ℕ) : Prop :=
  ∀ i j p, p ∈ C i → p ∈ C j → i=j

def factors (C : ι → Set ℕ) (n : ℕ) (i : ι) :=
  n.primeFactors.filter (fun p ↦ p ∈ C i)

def counts (C : ι → Set ℕ) (n : ℕ) (i : ι) := (factors C n i).card

def layer (C : ι → Set ℕ) (j : ι → ℕ) (n : ℕ) : Prop :=
  Squarefree n ∧ (∀ p ∈ n.primeFactors, ∃ i, p ∈ C i) ∧ counts C n = j

def products (C : ι → Set ℕ) (b : ℕ) (j : ι → ℕ) : ℝ :=
  ∑' m : ℕ, if layer C j m then 1/((b:ℝ)^m - 1) else 0

def ways (j x : ι → ℕ) := ∏ i, (x i).choose (j i)

def assemble (S : ι → Finset ℕ) := ∏ p ∈ univ.biUnion S, p

variable {C : ι → Set ℕ} {n : ℕ}

theorem rebuild {j} (hn : layer C j n) : assemble (factors C n) = n := by
  have hu : univ.biUnion (factors C n) = n.primeFactors := by
    ext p
    rw [mem_biUnion]
    constructor
    · rintro ⟨_,_,hi⟩
      exact (mem_filter.mp hi).1
    intro hp
    obtain ⟨i,hi⟩ := hn.2.1 p hp
    exact ⟨i,mem_univ _,mem_filter.mpr ⟨hp,hi⟩⟩
  rw [assemble,hu,Nat.prod_primeFactors_of_squarefree hn.1]

def choices (C : ι → Set ℕ) (n : ℕ) (j : ι → ℕ) : Finset (ι → Finset ℕ) :=
  Fintype.piFinset (fun i ↦ (factors C n i).powersetCard (j i))

theorem coefficient (sep : separated C) (n : ℕ) (j : ι → ℕ) (hn : n ≠ 0) :
    (n.divisors.filter (layer C j)).card = ways j (counts C n) := by
  have part {S} (hs : S ∈ choices C n j) (i : ι) :=
    mem_powersetCard.mp (Fintype.mem_piFinset.mp hs i)
  have sub {S} (hs : S ∈ choices C n j) : univ.biUnion S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp ((part hs i).1 hi)).1
  have primes {S} (hs : S ∈ choices C n j) :
      (assemble S).primeFactors = univ.biUnion S :=
    Nat.primeFactors_prod (fun _ hp ↦ Nat.prime_of_mem_primeFactors (sub hs hp))
  have recover {S} (hs : S ∈ choices C n j) : factors C (assemble S) = S := by
    funext i
    ext p
    rw [factors,primes hs,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨k,_,hk⟩,hp⟩
      have he := sep k i p (mem_filter.mp ((part hs k).1 hk)).2 hp
      exact he ▸ hk
    · intro hp
      exact ⟨⟨i,mem_univ _,hp⟩,(mem_filter.mp ((part hs i).1 hp)).2⟩
  have hc : (choices C n j).card = ways j (counts C n) := by
    simp [choices,Fintype.card_piFinset,card_powersetCard,ways,counts]
  rw [← hc]
  refine card_bij' (fun m _ ↦ factors C m) (fun S _ ↦ assemble S) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hd,_,_,eq⟩ := mem_filter.mp hm
    refine Fintype.mem_piFinset.mpr fun i ↦ mem_powersetCard.mpr ⟨?_,congrFun eq i⟩
    exact filter_subset_filter _ (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn)
  · intro S hs
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn⟩,?_,?_,?_⟩
    · exact (prod_dvd_prod_of_subset _ _ _ (sub hs)).trans (Nat.prod_primeFactors_dvd _)
    · have ht := Nat.squarefree_prod_primeFactors (assemble S)
      rw [primes hs] at ht
      exact ht
    · rw [primes hs]
      intro p hp
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
      exact ⟨i,(mem_filter.mp ((part hs i).1 hi)).2⟩
    · funext i
      rw [counts,recover hs]
      exact (part hs i).2
  · exact fun _ hm ↦ rebuild (mem_filter.mp hm).2
  exact fun _ hs ↦ recover hs
end PrimeClasses
