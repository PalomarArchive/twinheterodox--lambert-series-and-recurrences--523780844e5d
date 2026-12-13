module

public import PrimePairs.Edges

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

def crossing (E : Set ℕ) (V X : Finset ℕ) := ∑ p ∈ X, (neighbors E V p).card

def primeSet (V : Finset ℕ) := ∀ p ∈ V, Nat.Prime p

variable {E : Set ℕ} {V X Y U G : Finset ℕ}

theorem primeSet.sub (h : primeSet V) (hU : U ⊆ V) : primeSet U :=
  fun p hp => h p (hU hp)

theorem primeSet.union (h : primeSet V) (hU : primeSet U) : primeSet (V ∪ U) := by
  intro p hp
  exact (mem_union.mp hp).elim (h p) (hU p)

theorem crossing_weight (E : Set ℕ) (hx : primeSet X) (hv : primeSet V) (hd : Disjoint X V) :
    crossing E V X ≤ weight E (V ∪ X) := by
  let t := fun p => (neighbors E V p).image (p * ·)
  have hs : X.biUnion t ⊆ supported E (V ∪ X) := by
    intro n hn
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨hq',he⟩ := mem_filter.mp hq
    exact mem_supported (mem_union_right _ hp) (mem_union_left _ hq') he
  have hcard (p) (hp : p ∈ X) : (t p).card = (neighbors E V p).card :=
    card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (hx p hp).pos h)
  have hpw : (X : Set ℕ).PairwiseDisjoint t := by
    intro p hp q hq hn
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨r,_,rfl⟩ := mem_image.mp ha
    obtain ⟨s,hs,he⟩ := mem_image.mp hb
    have pp := hx p hp
    have hdv : p ∣ q*s := he.symm ▸ dvd_mul_right p r
    rcases pp.dvd_mul.mp hdv with h|h
    · exact hn ((Nat.prime_dvd_prime_iff_eq pp (hx q hq)).mp h)
    have hvs := (mem_filter.mp hs).1
    exact disjoint_left.mp hd hp (((Nat.prime_dvd_prime_iff_eq pp (hv s hvs)).mp h).symm ▸ hvs)
  exact (sum_congr rfl hcard).symm.le.trans ((card_biUnion hpw).symm.le.trans (card_le_card hs))

theorem crossing_union (E : Set ℕ) (V U X : Finset ℕ) :
    crossing E (V ∪ U) X ≤ crossing E V X + crossing E U X := by
  unfold crossing
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  unfold neighbors
  rw [filter_union]
  exact card_union_le ..

theorem halve (E : Set ℕ) (G V X : Finset ℕ) :
    ∃ U ⊆ V, 2*U.card ≤ V.card+1 ∧ crossing E (G ∪ V) X ≤ 2*crossing E (G ∪ U) X := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (show V.card/2 ≤ V.card by omega)
  let B := V \ A
  have hb : B ⊆ V := sdiff_subset
  have he : (G ∪ A) ∪ (G ∪ B) = G ∪ V := by
    rw [union_assoc,← union_assoc A,union_comm A G,union_assoc G A]
    simp [B,union_sdiff_of_subset ha]
  have hu := crossing_union E (G ∪ A) (G ∪ B) X
  rw [he] at hu
  by_cases h : crossing E (G ∪ B) X ≤ crossing E (G ∪ A) X
  · exact ⟨A,ha,by omega,by omega⟩
  have hc' : B.card = V.card-A.card := card_sdiff_of_subset ha
  exact ⟨B,hb,by omega,by omega⟩

theorem quarter (E : Set ℕ) (G V X : Finset ℕ) :
    ∃ U ⊆ V, 4*U.card ≤ V.card+3 ∧ crossing E (G ∪ V) X ≤ 4*crossing E (G ∪ U) X := by
  obtain ⟨A,hA,hs,hx⟩ := halve E G V X
  obtain ⟨U,hU,ht,hy⟩ := halve E G A X
  exact ⟨U,hU.trans hA,by omega,by omega⟩

end PrimePairs
