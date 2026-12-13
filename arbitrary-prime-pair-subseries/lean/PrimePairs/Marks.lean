module

public import PrimePairs.Retest

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {E : Set ℕ} {G U V Z : Finset ℕ} {M t R P D Y Y' : ℕ}

theorem large_witness (hg : G.card ≤ 1) (hw : M ≤ weight E (G ∪ V))
    (hbig : (16*R+5)^2 < M) : 16*R+5 ≤ V.card := by
  by_contra! h
  have hl : (G ∪ V).card ≤ 16*R+5 := (card_union_le ..).trans (by omega)
  exact hbig.not_ge (hw.trans ((weight_bound ..).trans (Nat.pow_le_pow_left hl 2)))

theorem trim_bound (hg : G.card ≤ 1) (hw : M ≤ weight E (G ∪ V))
    (hbig : (16*R+5)^2 < M) (hr : 0 < R)
    (ht : V.card * (weight E (G ∪ V) - M) ≤ 2*weight E (G ∪ V)) :
    weight E (G ∪ V) ≤ M + M/R := by
  have hv := large_witness hg hw hbig
  have hle := (Nat.mul_le_mul_right (weight E (G ∪ V) - M)
    (show 2*(R+1) ≤ V.card by omega)).trans ht
  have hd : (weight E (G ∪ V) - M) * R ≤ M := by
    rw [mul_assoc,add_mul,one_mul,mul_comm R] at hle
    omega
  have hh := (Nat.le_div_iff_mul_le hr).mpr hd
  omega

def allMarks (T : ι → Finset ℕ) := univ.biUnion T

structure Marks (E : Set ℕ) (G : Finset ℕ) (D Y Y' M R : ℕ) (T : ι → Finset ℕ)
    (bad : Finset ℕ) : Prop where
  privateSet : ∀ i, T i ⊆ free D Y G
  separate : Pairwise (Function.onFun Disjoint T)
  small : ∀ i, (T i).card ≤ 2*M
  weight_on : ∀ i, M ≤ weight E (G ∪ T i) ∧ weight E (G ∪ T i) ≤ M + M/R
  outside : bad ⊆ free D Y' G
  control : ∀ i, ∀ p ∈ free D Y' G, p ∉ bad → p ∉ T i →
    (neighbors E (G ∪ T i) p).card ≤ M/R

theorem mark_selection (hg : G.card ≤ 1) (hp : primeSet G)
    (hr : 0 < R) (hbig : (16*R+5)^2 < M)
    (hy : Y ≤ Y') (hz : Z ⊆ free D Y' G) (ht : t ≤ 2*M)
    (h : Rich E G (free D Y G \ Z) M t P)
    (hs : ∀ W ⊆ free D Y' G \ Z, 2*W.card ≤ t → weight E (G ∪ W) < M)
    (F : Finset ℕ) (hf : F.card + Fintype.card ι*(2*M) ≤ P) :
    ∃ (T : ι → Finset ℕ) (bad : Finset ℕ), Marks E G D Y Y' M R T bad ∧
      (∀ i, Disjoint (T i) F) ∧ bad.card ≤ Z.card + Fintype.card ι*(4*R) := by
  let Q := P-F.card
  have hQ : Fintype.card ι*t ≤ Q := by
    have := Nat.mul_le_mul_left (Fintype.card ι) ht
    unfold Q
    omega
  have h' : Rich E G (free D Y G \ Z) M t (Q+F.card) := by
    rwa [Nat.sub_add_cancel (show F.card ≤ P by omega)]
  obtain ⟨A,hsep,ha⟩ := (h'.delete (le_refl F.card)).disjoint hQ
  choose T hsub hlo hcost using fun i => trim E G (A i) (ha i).2.2
  let U := free D Y' G \ Z
  have hT (i) : T i ⊆ U :=
    (hsub i).trans ((ha i).1.trans (sdiff_subset.trans (sdiff_subset_sdiff
      (free_mono D G hy) (Subset.refl Z))))
  have size (i) := (card_le_card (hsub i)).trans (ha i).2.1
  let B := fun i => heavy E (G ∪ T i) U (M/R)
  let bad := Z ∪ univ.biUnion B
  have hB (i) : (B i).card ≤ 4*R := by
    have hl := large_witness hg (hlo i) hbig
    exact (few_heavy (hT i) ((free_primes D Y' G).sub sdiff_subset) hp (size i)
      (by have := size i; omega) hr hs).le
  refine ⟨T,bad,⟨?_,?_,fun i => (size i).trans ht,?_,?_,?_⟩,?_,?_⟩
  · intro i
    exact (hsub i).trans ((ha i).1.trans (sdiff_subset.trans sdiff_subset))
  · exact fun i j hij => (hsep hij).mono (hsub i) (hsub j)
  · exact fun i => ⟨hlo i,trim_bound hg (hlo i) hbig hr (hcost i)⟩
  · apply union_subset hz
    intro p hh
    obtain ⟨i,_,hb⟩ := mem_biUnion.mp hh
    exact (mem_sdiff.mp (mem_filter.mp hb).1).1
  · intro i p hpu hn hn'
    by_contra! hhigh
    have hpG := (mem_free.mp hpu).2.2
    have hpZ : p ∉ Z := fun he => hn (mem_union_left _ he)
    exact hn (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hpu,hpZ⟩,by simp [hpG,hn'],hhigh⟩⟩))
  · exact fun i => disjoint_left.mpr fun _ hm => (mem_sdiff.mp ((ha i).1 (hsub i hm))).2
  · exact (card_union_le ..).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul univ B _ (fun i _ => hB i)) _)

end PrimePairs
