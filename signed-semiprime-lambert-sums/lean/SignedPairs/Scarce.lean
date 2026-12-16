module

public import SignedPairs.Rectangles

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset


open PrimeWords

def Scarce (f : ℕ → ℤ) (r N : ℕ) :=
  ∀ S, Nice N S → #S = r → (common f S).Finite

def Apart (f : ℕ → ℤ) (S : Finset ℕ) :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → f (p*q) = 0

variable {r N : ℕ} {f : ℕ → ℤ} {V : Set ℕ}

theorem Scarce.avoid (h : Scarce f r N) (hv : V.Infinite)
    (hi : ∀ p ∈ V, Nat.Prime p ∧ N < p) :
    ∃ U ⊆ V, U.Infinite ∧ ∀ p ∈ U, {q ∈ U | f (p*q) ≠ 0}.Finite := by
  classical
  let J (T : Finset ℕ) := {q ∈ V | q ∉ T ∧ ∀ p ∈ T, f (p*q) ≠ 0}
  let P (k : ℕ) := ∃ T : Finset ℕ, ↑T ⊆ V ∧ #T = k ∧ (J T).Infinite
  have z : P 0 := ⟨∅,by simp,card_empty,by simpa [J] using hv⟩
  obtain ⟨T,hT,he,ht⟩ := Nat.findGreatest_spec (P:=P) (Nat.zero_le r) z
  have hr : #T < r := by
    apply lt_of_le_of_ne (he.le.trans (Nat.findGreatest_le _))
    exact fun e => ht ((h T (fun p hp => hi p (hT hp)) e).subset
      (fun q hq => ⟨(hi q hq.1).1,hq.2.2⟩))
  refine ⟨J T,fun _ hq => hq.1,ht,fun p hp => ?_⟩
  by_contra hn
  have hy : P (#T+1) := by
    refine ⟨insert p T,?_,card_insert_of_notMem hp.2.1,?_⟩
    · intro a ha
      exact (mem_insert.mp ha).elim (fun e => e.symm ▸ hp.1) (fun hx => hT hx)
    refine (Set.Infinite.sdiff hn (Set.finite_singleton p)).mono ?_
    intro q hq
    obtain ⟨⟨⟨hqv,hqt,hqa⟩,hne⟩,hqp⟩ := hq
    refine ⟨hqv,fun hh => (mem_insert.mp hh).elim hqp hqt,fun a ha => ?_⟩
    rcases mem_insert.mp ha with rfl|ha
    · exact hne
    exact hqa a ha
  have := Nat.le_findGreatest hr hy
  omega

theorem Scarce.apart (h : Scarce f r N) (hv : V.Infinite)
    (hi : ∀ p ∈ V, Nat.Prime p ∧ N < p) (t : ℕ) :
    ∃ S : Finset ℕ, ↑S ⊆ V ∧ #S = t ∧ Apart f S := by
  obtain ⟨U,hU,hu,hs⟩ := h.avoid hv hi
  suffices aux : ∃ S : Finset ℕ, ↑S ⊆ U ∧ #S = t ∧ Apart f S by
    obtain ⟨S,hS,he,ha⟩ := aux
    exact ⟨S,hS.trans hU,he,ha⟩
  induction t with
  | zero => exact ⟨∅,by simp,card_empty,by simp [Apart]⟩
  | succ t ih =>
    obtain ⟨S,hS,he,ha⟩ := ih
    have hf := S.finite_toSet.biUnion (t:=fun p => {q ∈ U | f (p*q) ≠ 0})
      (fun p hp => hs p (hS hp))
    obtain ⟨q,hq,hq'⟩ := (hu.sdiff (S.finite_toSet.union hf)).nonempty
    have hz (p) (hp : p ∈ S) : f (p*q) = 0 := by
      by_contra hn
      exact hq' (Or.inr (Set.mem_biUnion hp ⟨hq,hn⟩))
    refine ⟨insert q S,?_,by rw [card_insert_of_notMem (fun hq => hq' (Or.inl hq)),he],?_⟩
    · intro a ha'
      exact (mem_insert.mp ha').elim (fun e => e.symm ▸ hq) (fun hx => hS hx)
    intro a hA b hB hn
    rcases mem_insert.mp hA with rfl|haS <;> rcases mem_insert.mp hB with rfl|hbS
    · exact (hn rfl).elim
    · rw [mul_comm]; exact hz b hbS
    · exact hz _ haS
    exact ha a haS b hbS hn


theorem Scarce.mild {c C M A : ℕ} (h : Scarce f r N) (hm : Nice N M.primeFactors)
    (hc : 0 < c) (hc' : #c.primeFactors ≤ 1) (hM : 0 < M) (hw : Bounded f C)
    (ha : (1+r)*C ≤ A) :
    ∃ Y, Mild f (c*M) Y A := by
  classical
  have hi := (M.primeFactors.powersetCard r).finite_toSet.biUnion (t:=common f)
    (fun S hS => h S (fun a ha => hm a ((mem_powersetCard.mp hS).1 ha))
      (mem_powersetCard.mp hS).2)
  obtain ⟨Y,hY⟩ := hi.bddAbove
  refine ⟨Y,fun p hp hy => ?_⟩
  let act := fun q => f (q*p) ≠ 0
  have small : #(M.primeFactors.filter act) < r := by
    by_contra! he
    obtain ⟨S,hs,he⟩ := exists_subset_card_eq he
    apply hy.not_ge
    apply hY
    exact Set.mem_iUnion₂.mpr ⟨S,mem_powersetCard.mpr ⟨hs.trans (filter_subset ..),he⟩,
      hp,fun q hq => (mem_filter.mp (hs hq)).2⟩
  let F := (c*M).primeFactors.filter act
  have hsub : F ⊆ c.primeFactors ∪ M.primeFactors.filter act := by
    intro q hq
    obtain ⟨hqe,ha'⟩ := mem_filter.mp hq
    rw [Nat.primeFactors_mul hc.ne' hM.ne',mem_union] at hqe
    exact mem_union.mpr (hqe.imp_right fun hh => mem_filter.mpr ⟨hh,ha'⟩)
  have hh : #F ≤ 1+r :=
    (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add hc' small.le))
  have eq : ∑ q ∈ F, f (q*p) = ∑ q ∈ (c*M).primeFactors, f (q*p) :=
    sum_subset (filter_subset ..) (fun q hq hn => by
      by_contra he
      exact hn (mem_filter.mpr ⟨hq,he⟩))
  rw [← eq]
  apply (norm_sum F _ (fun q _ => hw (q*p))).trans
  exact_mod_cast (Nat.mul_le_mul_right C hh).trans ha

end SignedPairs
