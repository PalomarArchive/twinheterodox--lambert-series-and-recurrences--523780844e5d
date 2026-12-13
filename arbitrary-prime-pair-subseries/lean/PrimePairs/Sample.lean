module

public import PrimePairs.Moduli

@[expose] public section
noncomputable section
namespace PrimePairs.Network
open Finset
open scoped Classical
open PrimeProducts (outside)

variable {α β : Type} [Fintype α] [Fintype β] {K H D Y N M L R Y' : ℕ} {G bad C : Finset ℕ}
    {E : Set ℕ} {T : α × β → Finset ℕ} {s : Network α β K H (base D G)}

structure Sample (s : Network α β K H (base D G)) (T : α × β → Finset ℕ)
    (bad C : Finset ℕ) (x : α × β → Bool) (n N L : ℕ) : Prop where
  small : n+(K+1) ≡ smallCenter D G [MOD D.factorial]
  center : ∀ p ∈ G, p ∣ n+(K+1)
  pinned : ∀ p ∈ C, ∀ i, p ∣ n + s.atPos i ↔ active T x p i
  bounded : ∀ i, n + s.atPos i ≤ N^2
  few : ∀ i, (outside (s.modulus C) (n + s.atPos i)).card ≤ L
  blocks : ∀ i, ∀ p ∈ bad, p.Coprime (s.modulus C) → ¬ p ∣ n + s.atPos i

theorem sampling (hg : primeSet G) (hc : Chosen (M := M) s T Y bad C)
    (hm : Marks E G D Y Y' M R T bad)
    (hd : Fintype.card (Pos α β K H) ≤ D)
    (hf : ∀ t, Disjoint (T t) s.forbidden) (y : ℕ)
    (hn : N = 2^y) (hn' : s.modulus C ≤ N)
    (hsize : ∀ i, s.modulus C + s.atPos i ≤ N)
    (hL : 2*(Fintype.card (Pos α β K H)*(2*(y+2))) ≤ 2^L)
    (hb : 4*(Fintype.card (Pos α β K H)*bad.card) ≤ Y) (hy : Y ≤ N)
    (r : ℕ) (x : α × β → Bool) :
    ∃ n, n ≡ r [MOD s.step] ∧ Sample s T bad C x n N L := by
  obtain ⟨a,ha⟩ := combine hc hg hd hm.separate hf r x
  let W := s.modulus C
  let z := a%W
  have hz : z < W := Nat.mod_lt _ (pos_modulus hc hg)
  let f := fun i => z + s.atPos i
  let B := bad.filter (Y < ·)
  have hB : 4*((univ : Finset (Pos α β K H)).card*B.card) ≤ Y :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_filter_le ..))).trans hb
  have hs (i) (_ : i ∈ univ) : 0 < f i ∧ f i ≤ N :=
    ⟨Nat.add_pos_right _ (s.atPos_pos i),(Nat.add_le_add_right hz.le _).trans (hsize i)⟩
  obtain ⟨j,hj,hj'⟩ := PrimeClasses.avoid_shift univ y N W L f B hn hs hn' hL
    (hB.trans hy) (fun p hp => hB.trans (mem_filter.mp hp).2.le)
  let n := z + W*j
  have he (i) : n + s.atPos i = f i + W*j := by unfold f n;omega
  have hcon : n ≡ a [MOD W] := (PrimeProducts.mod_step ..).trans (Nat.mod_modEq ..)
  obtain ⟨hr,hs',hg',hp⟩ := ha n hcon
  refine ⟨n,hr,hs',hg',hp,?_,?_,?_⟩
  · intro i
    rw [he,sq]
    have h := (hs i (mem_univ _)).2
    have ht := Nat.mul_le_mul_left N (show j+1 ≤ N from hj)
    have hmul := Nat.mul_le_mul_right j (show W ≤ N from hn')
    rw [Nat.mul_succ] at ht
    omega
  · intro i
    rw [he]
    exact (hj' i (mem_univ _)).1
  intro i p hp hc'
  rw [he]
  by_cases h : Y < p
  · exact (hj' i (mem_univ _)).2 p (mem_filter.mpr ⟨hp,h⟩) hc'
  have pr := free_primes _ _ _ _ (hm.outside hp)
  have nd := pr.coprime_iff_not_dvd.mp hc'
  have hnstep : ¬ p ∣ s.step := fun h => nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  exact (nd (dvd_mul_of_dvd_right (show p ∣ ∏ p ∈ C, p from
    dvd_prod_of_mem id (hc.covers p hp (le_of_not_gt h) hnstep)) _)).elim

end PrimePairs.Network
