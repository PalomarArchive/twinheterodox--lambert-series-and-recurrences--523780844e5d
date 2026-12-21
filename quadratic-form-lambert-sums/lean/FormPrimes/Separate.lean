module

public import FormPrimes.Characters

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

open scoped NumberTheorySymbols

theorem product_sign (s : Finset ℕ) (p r : ℕ)
    (h : ∀ q ∈ s, J((q:ℤ) | p) = if q = r then -1 else 1) :
    J(((∏ q ∈ s, q : ℕ):ℤ) | p) = if r ∈ s then -1 else 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [prod_insert hq,Nat.cast_mul,jacobiSym.mul_left,h q (mem_insert_self _ _),
      ih (fun _ ht => h _ (mem_insert_of_mem ht))]
    by_cases e : q = r
    · subst q
      simp [hq]
    simp [e,Ne.symm e]

theorem prescribe_prime (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q) (r N : ℕ)
    (v : ℤ) (hv : v = 1 ∨ v = -1) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ J(-1 | p) = v ∧
      ∀ q ∈ s, J((q:ℤ) | p) = if q = r then -1 else 1 := by
  obtain ⟨a,ha,ha2,hv',hw⟩ := sign_eight v (if 2 = r then -1 else 1) hv (by split <;> omega)
  have hs' : ∀ q ∈ s.erase 2, Nat.Prime q ∧ q ≠ 2 :=
    fun q h => ⟨hs _ (mem_erase.mp h).2,(mem_erase.mp h).1⟩
  obtain ⟨b,hb,hd⟩ := prescribe _ hs' a ha r
  have h0 := Finset.prod_pos (s:=s.erase 2) (f:=id) (fun q ht => (hs' q ht).1.pos)
  obtain ⟨p,hp,hpr,ht⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (ne_of_gt (Nat.mul_pos (by decide : 0 < 8) h0)) hb
  obtain ⟨hp8,hq⟩ := hd p ht
  obtain ⟨hp2,hp4,hv2,hw2⟩ := reduce_eight ha2 hp8
  refine ⟨p,hp,hpr,hv2.trans hv',?_⟩
  intro q h
  by_cases e : q = 2
  · subst q
    simpa using hw2.trans hw
  rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ((hs q h).odd_of_ne_two e)) hp2,
    hq q (mem_erase.mpr ⟨e,h⟩),hp4]
  split_ifs <;> omega

theorem separate_prime {k l : ℕ} (hk : Squarefree k) (hl : Squarefree l)
    (hne : k ≠ l) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ J(-(k:ℤ) | p) = 1 ∧ J(-(l:ℤ) | p) = -1 := by
  obtain ⟨r,hr⟩ := not_forall.mp (mt (Nat.Squarefree.ext_iff hk hl).mpr hne)
  obtain ⟨hr,hd⟩ := not_imp.mp hr
  let s := k.primeFactors ∪ l.primeFactors
  have hs : ∀ q ∈ s, Nat.Prime q := by
    intro q h
    rcases mem_union.mp h with h|h <;> exact Nat.prime_of_mem_primeFactors h
  obtain ⟨p,hp,hpr,hv,hq⟩ := prescribe_prime s hs r N (if r ∣ k then -1 else 1)
    (by split <;> omega)
  have he : ∀ n : ℕ, Squarefree n → n.primeFactors ⊆ s →
      J(-(n:ℤ) | p) = (if r ∣ k then -1 else 1) * (if r ∣ n then -1 else 1) := by
    intro n hn ht
    have h := product_sign n.primeFactors p r (fun q h => hq q (ht h))
    rw [Nat.prod_primeFactors_of_squarefree hn] at h
    rw [neg_eq_neg_one_mul,jacobiSym.mul_left,hv,h]
    simp [Nat.mem_primeFactors,hr,hn.ne_zero]
  refine ⟨p,hp,hpr,?_⟩
  rw [he k hk subset_union_left,he l hl subset_union_right]
  split_ifs <;> first | decide | tauto

end FormPrimes
