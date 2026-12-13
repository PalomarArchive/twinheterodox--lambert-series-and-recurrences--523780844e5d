module

public import PrimePairs.Pin

@[expose] public section
noncomputable section
namespace PrimePairs.Network
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β] {K H D Y Y' M R : ℕ} {G bad C : Finset ℕ}
    {E : Set ℕ} {T : α × β → Finset ℕ} {s : Network α β K H (base D G)}

def modulus (s : Network α β K H (base D G)) (C : Finset ℕ) :=
  s.step * base D G * ∏ p ∈ C, p

structure Chosen (s : Network α β K H (base D G)) (T : α × β → Finset ℕ)
    (Y : ℕ) (bad C : Finset ℕ) : Prop where
  freeSet : C ⊆ free D Y G
  stepClean : ∀ p ∈ C, Nat.Coprime p s.step
  marked : ∀ t, T t ⊆ C
  covers : ∀ p ∈ bad, p ≤ Y → ¬ p ∣ s.step → p ∈ C
  size : C.card ≤ Fintype.card (α × β) * (2*M) + bad.card

theorem choose_moduli (hm : Marks E G D Y Y' M R T bad)
    (hf : ∀ t, Disjoint (T t) s.forbidden) :
    ∃ C, Chosen (M := M) s T Y bad C := by
  let A := bad.filter fun p => p ≤ Y ∧ ¬ p ∣ s.step
  have hs : A ⊆ free D Y G := by
    intro p hp
    obtain ⟨h,hp',_⟩ := mem_filter.mp hp
    obtain ⟨⟨_,pr⟩,hx⟩ := mem_free.mp (hm.outside h)
    exact mem_free.mpr ⟨⟨hp',pr⟩,hx⟩
  refine ⟨allMarks T ∪ A,⟨?_,?_,?_,?_,?_⟩⟩
  · refine union_subset ?_ hs
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact hm.privateSet i hi
  · intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact (s.safe (free_primes _ _ _ _ (hm.privateSet i hi)) (disjoint_left.mp (hf i) hi)).1
    exact (free_primes _ _ _ _ (hs h)).coprime_iff_not_dvd.mpr (mem_filter.mp h).2.2
  · exact fun t _ hp => mem_union_left _ (mem_biUnion.mpr ⟨t,mem_univ _,hp⟩)
  · exact fun p hp hy hd => mem_union_right _ (mem_filter.mpr ⟨hp,hy,hd⟩)
  exact (card_union_le ..).trans (Nat.add_le_add
    (card_biUnion_le_card_mul _ _ _ (fun t _ => hm.small t)) (card_filter_le ..))

variable (hc : Chosen (M := M) s T Y bad C)
include hc

theorem pos_modulus (hg : primeSet G) : 0 < s.modulus C :=
  Nat.mul_pos (Nat.mul_pos s.step_pos (base_pos D hg))
    (prod_pos fun _ h => (free_primes _ _ _ _ (hc.freeSet h)).pos)

theorem mod_bound (hy : 0 < Y) :
    s.modulus C ≤ s.step * base D G * Y^(Fintype.card (α × β)*(2*M)+bad.card) :=
  Nat.mul_le_mul_left _ ((prod_le_pow_card _ _ Y
    (fun _ h => (mem_free.mp (hc.freeSet h)).1.1)).trans (Nat.pow_le_pow_right hy hc.size))

theorem combine (hg : primeSet G) (hD : Fintype.card (Pos α β K H) ≤ D)
    (hsep : Pairwise (Function.onFun Disjoint T))
    (hf : ∀ t, Disjoint (T t) s.forbidden) (r : ℕ) (x : α × β → Bool) :
    ∃ a, ∀ n, n ≡ a [MOD s.modulus C] →
      n ≡ r [MOD s.step] ∧ (n+(K+1) ≡ smallCenter D G [MOD D.factorial]) ∧
      (∀ p ∈ G, p ∣ n+(K+1)) ∧
      ∀ p ∈ C, ∀ i, p ∣ n + s.atPos i ↔ active T x p i := by
  have cp := (free_primes _ _ _).sub hc.freeSet
  choose! w hw using fun p hp => s.prescribe hsep hf x (cp p hp)
    (hD.trans_lt (mem_free.mp (hc.freeSet hp)).2.1)
  obtain ⟨b,hb⟩ := base_residue hg D (K+1)
  obtain ⟨c,hr,hb'⟩ := Nat.chineseRemainder s.clean r b
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset w id C
    (fun p hp => (cp p hp).ne_zero)
    (fun p hp q hq hn => (Nat.coprime_primes (cp p hp) (cp q hq)).mpr hn)
  have hcop : (s.step * base D G).Coprime (∏ p ∈ C, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp =>
      ((hc.stepClean p hp).mul_right (free_clean hg (hc.freeSet hp))).symm
  obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder hcop c z
  refine ⟨a,?_⟩
  intro n hn
  unfold modulus at hn
  have h := (Nat.ModEq.of_mul_right _ hn).trans ha
  obtain ⟨hsmall,hg'⟩ := hb n ((Nat.ModEq.of_mul_left _ h).trans hb')
  refine ⟨(Nat.ModEq.of_mul_right _ h).trans hr,hsmall,hg',fun p hp => hw p hp n ?_⟩
  exact (((Nat.ModEq.of_mul_left _ hn).trans ha').of_dvd
    (show p ∣ ∏ p ∈ C, p from dvd_prod_of_mem id hp)).trans (hz p hp)

end PrimePairs.Network
