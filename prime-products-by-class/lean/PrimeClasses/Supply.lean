module

public import PrimeClasses.Budget

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
open PrimeProducts (tower budget Node rough)

variable {ι : Type} [Fintype ι] {C : ι → Set ℕ} {U : Finset ι} {D V M T : ℕ}

structure Supply (C : ι → Set ℕ) (U : Finset ι) (D V M : ℕ) : Prop where
  many : ∀ i ∈ U, M*M ≤ (pool C D (tower V 1) i).card
  few : ∀ i, i ∉ U → (pool C D ((tower V 32)^2) i).card ≤ M*M

theorem Supply.cover (s : Supply C U D V M) :
    ∃ A : Finset ℕ, Covers C U D (tower V 32) A ∧
      A.card ≤ Fintype.card ι * (M*M) ∧ ∀ p ∈ A, D < p := by
  let F := univ \ U
  let G := pool C D ((tower V 32)^2)
  refine ⟨F.biUnion G,?_,?_,?_⟩
  · intro i hi p hp hd hy
    exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd,hy⟩,hp⟩⟩
  · exact (card_biUnion_le_card_mul F G (M*M) (fun i hi => s.few i (mem_sdiff.mp hi).2)).trans
      (Nat.mul_le_mul_right _ (card_le_univ _))
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact (mem_Ioc.mp (mem_filter.mp hi).1).1

theorem Supply.allocate (s : Supply C U D V M) (sep : separated C) (hp : primesOnly C)
    (S : Finset Node) (hs : S.card+1 ≤ M) (hv : 4 ≤ V) (hm : Fintype.card ι*M ≤ V)
    (w : ι → ℕ) (hu : ∀ i, 0 < w i ↔ i ∈ U) (ht : ∀ i, T^w i ≤ M) :
    ∃ (R : ℕ) (r : Node → ℕ), 0 < R ∧ R ≤ tower V 2 ∧ rough D R ∧ counts C R = target w T ∧
      (∀ i ∈ S, r i ≤ tower V 2) ∧
      (∀ i ∈ S, 0 < r i ∧ rough D (r i) ∧ counts C (r i) = quota U M) ∧
      (S : Set Node).Pairwise (Function.onFun Nat.Coprime r) ∧ ∀ i ∈ S, R.Coprime (r i) := by
  let f : Option S → ι → ℕ := fun x => match x with
    | none => target w T
    | some _ => quota U M
  have hf : ∀ t i, f t i ≤ M := by
    rintro (_|t) i
    · change target w T i ≤ M
      unfold target
      split <;> first | exact Nat.zero_le _ | exact ht i
    by_cases hi : i ∈ U <;> simp [f,quota,hi]
  have h (i) (hi : ∃ t, 0 < f t i) : Fintype.card (Option S)*M ≤ (pool C D (tower V 1) i).card := by
    have hi' : i ∈ U := by
      by_contra hn
      have hz : w i = 0 := Nat.eq_zero_of_not_pos (mt (hu i).mp hn)
      obtain ⟨t,ht'⟩ := hi
      cases t <;> simp [f,target,quota,hn,hz] at ht'
    have hc : Fintype.card (Option S) ≤ M := by simpa using hs
    exact (Nat.mul_le_mul_right M hc).trans (s.many i hi')
  have hP : 0 < tower V 1 := by unfold tower;positivity
  obtain ⟨Q,hc,hQ⟩ := packs sep hp D (tower V 1) M f hf hP h
  have hsize (t) : Q t ≤ tower V 2 := (hQ t).size.trans
    ((Nat.pow_le_pow_right hP hm).trans_eq (budget V 1 hv (by decide)).2.1)
  have hr (t) : rough D (Q t) := fun p pp hd => ((hQ t).spec p pp hd).1
  let r := fun i : Node => if hi : i ∈ S then Q (some ⟨i,hi⟩) else 1
  have he (i) (hi : i ∈ S) : r i = Q (some ⟨i,hi⟩) := dite_eq_left hi
  refine ⟨Q none,r,(hQ none).pos,hsize _,hr _,(hQ none).cnt,?_,?_,?_,?_⟩
  · intro i hi
    rw [he i hi]
    exact hsize _
  · intro i hi
    rw [he i hi]
    exact ⟨(hQ _).pos,hr _,(hQ _).cnt⟩
  · intro i hi j hj hn
    change Nat.Coprime (r i) (r j)
    rw [he i hi,he j hj]
    exact hc fun h' => hn (congrArg Subtype.val (Option.some.inj h'))
  intro i hi
  rw [he i hi]
  exact hc (by simp)

end PrimeClasses
