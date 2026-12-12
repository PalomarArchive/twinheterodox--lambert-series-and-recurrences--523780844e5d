module

public import PrimeProducts.Residues

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

def reserveBound (D s M : ℕ) := D.factorial * ((D*2^(s*M))^M)^s

theorem dilations {ι : Type} (S : Finset ι) (u : ι → ℕ) (D M L m N : ℕ)
    (hu : Set.InjOn u (S : Set ι)) (hb : ∀ i ∈ S, u i < D)
    (hd : 0 < D) (hN : N = 2^m)
    (hs : 2 * reserveBound D S.card M + D.factorial*D ≤ N)
    (hl : S.card * (2*(m+2)) ≤ 2^L) :
    ∃ a : ℕ, 0 < a ∧ a ≤ N^2 ∧ a ≡ 1 [MOD D.factorial] ∧
      ∀ i ∈ S, let q := a + D.factorial*u i
               q ≤ N^2 ∧ M ≤ q.primeFactors.card ∧ q.primeFactors.card ≤ M+L := by
  obtain ⟨R,hc,hr⟩ := pool S D M hd
  let W := D.factorial * ∏ i ∈ S, R i
  have hW : 0 < W := Nat.mul_pos (Nat.factorial_pos _) (prod_pos fun i hi => (hr i hi).1)
  have hW' : W ≤ reserveBound D S.card M := by
    apply Nat.mul_le_mul_left
    rw [← prod_const]
    exact prod_le_prod fun i hi => (hr i hi).2.1
  obtain ⟨x,hx,hx',hxR⟩ := reserve S R u D (fun i hi =>
    ⟨(hr i hi).1,fun p hp h => ((hr i hi).2.2.2 p hp h).1⟩) hc
  change x < W at hx
  let y := fun i => x+W+D.factorial*u i
  have hy : ∀ i ∈ S, 0 < y i ∧ y i ≤ N := by
    intro i hi
    have := Nat.mul_le_mul_left D.factorial (hb i hi).le
    unfold y; omega
  obtain ⟨j,hj,hj'⟩ := choose_shift S m N W L y hN hy (by omega) hl
  let a := x+W+W*j
  have ha : 0 < a := by unfold a;omega
  have he : a ≡ x [MOD W] := by
    unfold a
    rw [add_assoc, add_comm W,← Nat.mul_succ]
    exact mod_step ..
  have hm := (he.of_dvd (dvd_mul_right ..)).trans hx'
  have hw : W ≤ N := by omega
  have hb' (v : ℕ) (hv : v ≤ N) : v+W*j ≤ N^2 := by
    rw [sq]
    nlinarith [Nat.mul_le_mul hw (show j+1 ≤ N from hj)]
  have hr' (i) (hi : i ∈ S) : R i ∣ a + D.factorial*u i :=
    ((he.add_right _).dvd_iff ((dvd_prod_of_mem R hi).trans (dvd_mul_left ..))).mpr (hxR i hi)
  refine ⟨a,ha,hb' _ (by omega),hm,?_⟩
  intro i hi q
  have heq : q = y i + W*j := by unfold q y a;omega
  have hq : 0 < q := by unfold q;omega
  have hsub := Nat.primeFactors_mono (hr' i hi) hq.ne'
  have hi' : q.primeFactors ∩ W.primeFactors ⊆ (R i).primeFactors := by
    intro p hp
    obtain ⟨hpq,hpw⟩ := mem_inter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hpq
    have hp' := Nat.dvd_of_mem_primeFactors hpq
    rcases pp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hpw) with h|h
    · exact (pp.not_dvd_one ((((mod_step a D.factorial (u i)).trans hm).dvd_iff h).mp hp')).elim
    obtain ⟨k,hk,hk'⟩ := prime_in_prod pp h
    have hu' := mod_distinct hm (hb i hi) (hb k hk) pp hp' (hk'.trans (hr' k hk))
    have hki : k = i := (hu hi hk hu').symm
    subst k
    exact Nat.mem_primeFactors.mpr ⟨pp,hk',(hr i hi).1.ne'⟩
  have h₁ : (R i).primeFactors.card ≤ q.primeFactors.card := card_le_card hsub
  have h₂ := card_le_card hi'
  have h₃ := prime_split W q hW.ne'
  have h₄ : (outside W q).card ≤ L := by rw [heq];exact hj' i hi
  have h₅ := (hr i hi).2.2.1
  refine ⟨heq ▸ hb' _ (hy i hi).2,?_,?_⟩ <;> omega

end PrimeProducts
