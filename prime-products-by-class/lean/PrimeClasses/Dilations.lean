module

public import PrimeClasses.Extras

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
open PrimeProducts (Node prime_in_prod rough reserve mod_step mod_distinct prime_conflict)

variable {ι : Type} {C : ι → Set ℕ} {U : Finset ι} {D Y : ℕ} {A : Finset ℕ}

def quota (U : Finset ι) (M : ℕ) (l : ι) := if l ∈ U then M else 0

theorem dilations (S : Finset Node) (B M L m N K : ℕ) (R : ℕ) (r : Node → ℕ)
    (hu : Set.InjOn Prod.fst (S : Set Node)) (hb : ∀ i ∈ S, i.1 < B)
    (hB : 2*B ≤ D) (hN : N = 2^m) (hY : N ≤ Y) (ha : Covers C U D Y A)
    (hs : 2 * (D.factorial * (∏ i ∈ S, r i) * R) + D.factorial*D ≤ N)
    (hl : 2*(S.card * (2*(m+2))) ≤ 2^L) (hK : K*L ≤ M)
    (ha' : 4*(S.card*A.card) ≤ D) (hA : ∀ p ∈ A, D < p)
    (hr : ∀ i ∈ S, 0 < r i ∧ rough D (r i) ∧ counts C (r i) = quota U M)
    (hc : (S : Set Node).Pairwise (Function.onFun Nat.Coprime r))
    (hR : 0 < R) (hR' : rough D R) (hcop : ∀ i ∈ S, R.Coprime (r i)) :
    ∃ a : ℕ, 0 < a ∧ a ≤ N^2 ∧ a ≡ 1 [MOD D.factorial] ∧ a ≡ D.factorial*B [MOD R] ∧
      ∀ i ∈ S, let q := a + D.factorial*i.1
               q ≤ N^2 ∧ ∀ l, quota U M l ≤ counts C q l ∧ K*(counts C q l-quota U M l) ≤ quota U M l := by
  let V := D.factorial * ∏ i ∈ S, r i
  let W := V * R
  have hW : 0 < W := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (prod_pos fun i hi => (hr i hi).1)) hR
  change 2*W + _ ≤ N at hs
  have hD : D ≤ N := by have := Nat.le_mul_of_pos_left D (Nat.factorial_pos D);omega
  obtain ⟨x,_,hx',hxR⟩ := reserve S r Prod.fst D (fun i hi => ⟨(hr i hi).1,(hr i hi).2.1⟩) hc
  have hco : R.Coprime V :=
    Nat.Coprime.mul_right (coprime_small hR') (Nat.coprime_prod_right_iff.mpr hcop)
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hco.symm x (D.factorial*B)
  let y := fun i : Node => z%W+W+D.factorial*i.1
  have hz0 := Nat.mod_lt z hW
  have hy : ∀ i ∈ S, 0 < y i ∧ y i ≤ N := by
    intro i hi
    have := Nat.mul_le_mul_left D.factorial (show i.1 ≤ D by have := hb i hi;omega)
    unfold y;omega
  obtain ⟨j,hj,hj'⟩ := avoid_shift S m N W L y A hN hy (by omega) hl (ha'.trans hD)
    (fun p hp => ha'.trans (hA p hp).le)
  let a := z%W+W+W*j
  have hpos : 0 < a := by unfold a;omega
  have he : a ≡ z [MOD W] := by
    unfold a
    rw [add_assoc,add_comm W,← Nat.mul_succ]
    exact (mod_step ..).trans (Nat.mod_modEq z W)
  have hx := (he.of_dvd (dvd_mul_right V R)).trans hz
  have hx' := (hx.of_dvd (dvd_mul_right ..)).trans hx'
  have hmark := (he.of_dvd (dvd_mul_left R V)).trans hz'
  have hw : W ≤ N := by omega
  have hb' (v : ℕ) (hv : v ≤ N) : v+W*j ≤ N^2 := by
    rw [sq]
    nlinarith [Nat.mul_le_mul hw (show j+1 ≤ N from hj)]
  have hr' (i) (hi : i ∈ S) : r i ∣ a + D.factorial*i.1 :=
    ((hx.add_right _).dvd_iff ((dvd_prod_of_mem r hi).trans (dvd_mul_left ..))).mpr (hxR i hi)
  refine ⟨a,hpos,hb' _ (by omega),hx',hmark,?_⟩
  intro i hi q
  have heq : q = y i + W*j := by unfold q y a;omega
  have hq : 0 < q := by unfold q;omega
  have hsize : q ≤ N^2 := heq.symm ▸ hb' _ (hy i hi).2
  have good : Good A W q L := heq.symm ▸ hj' i hi
  have hd (p) (hp : p ∈ q.primeFactors) (hpw : p ∣ W) : p ∣ r i := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have hp' := Nat.dvd_of_mem_primeFactors hp
    rcases pp.dvd_mul.mp hpw with hv|hv
    · rcases pp.dvd_mul.mp hv with h|h
      · exact (pp.not_dvd_one ((((mod_step a D.factorial i.1).trans hx').dvd_iff h).mp hp')).elim
      obtain ⟨k,hk,hk'⟩ := prime_in_prod pp h
      have hu' := mod_distinct hx' (by have := hb i hi;omega : i.1 < D)
        (by have := hb k hk;omega : k.1 < D) pp hp' (hk'.trans (hr' k hk))
      have hki : k = i := (hu hi hk hu').symm
      exact hki ▸ hk'
    exact (prime_conflict (marked_den hR' hmark (hb i hi) hB) pp hv hp').elim
  refine ⟨hsize,?_⟩
  intro l
  have hlu := congrFun (hr i hi).2.2 l
  refine ⟨hlu ▸ monotone_counts hq.ne' (fun _ _ hv => hv.trans (hr' i hi)) l,?_⟩
  by_cases hmem : l ∈ U
  · have hu' := good.extra (C:=C) (hr i hi).1.ne' hd l
    rw [hlu] at hu'
    rw [quota,ite_eq_left hmem] at *
    exact (Nat.mul_le_mul_left K (by omega : counts C q l - M ≤ L)).trans hK
  have hs' : factors C q l ⊆ factors C (r i) l := by
    intro p hp
    obtain ⟨hpq,hpc⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hpq
    have hl' : D < p := by
      by_contra! hn
      have hv := (Nat.Prime.dvd_factorial pp).mpr hn
      exact pp.not_dvd_one ((((mod_step a D.factorial i.1).trans hx').dvd_iff hv).mp
        (Nat.dvd_of_mem_primeFactors hpq))
    have hw' := good.scarce ha (hsize.trans (Nat.pow_le_pow_left hY _)) l hmem p hp hl'
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,hd p hpq hw',(hr i hi).1.ne'⟩,hpc⟩
  have hv : counts C q l ≤ quota U M l := (card_le_card hs').trans hlu.le
  rw [Nat.sub_eq_zero_of_le hv,mul_zero]
  exact Nat.zero_le _

end PrimeClasses
