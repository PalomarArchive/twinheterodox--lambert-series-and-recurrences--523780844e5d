module

public import LambertVariation.Traffic

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence.Experiment
open Finset Real Sieve Walk Filter
open scoped Classical

variable {a N K H Z i k j t n r b : ℕ} {f : ℕ → ℤ} {X y : ℝ}
  {U : Layout a N K H Z}

def slots (U : Layout a N K H Z) :=
  (Icc 1 K).biUnion (fun j => (U.tab.rows.image (fun i => U.tab.s i j)).image (Prod.mk j))

theorem mem (hi : i ∈ U.tab.rows) (hj : j ∈ Icc 1 K) : (j,U.tab.s i j) ∈ slots U :=
  mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ (mem_image_of_mem _ hi)⟩

theorem select (p : ↥(slots U)) :
    p.1.1 ∈ Icc 1 K ∧ ∃ i ∈ U.tab.rows, U.tab.s i p.1.1 = p.1.2 := by
  obtain ⟨j,hj,ht⟩ := mem_biUnion.mp p.2
  obtain ⟨x,hx,he⟩ := mem_image.mp ht
  rw [← he]
  exact ⟨hj,mem_image.mp hx⟩

def rep (p : ↥(slots U)) := Classical.choose (select p).2

def tape (U : Layout a N K H Z) (f : ℕ → ℤ) (b n : ℕ) (p : ↥(slots U)) :=
  (U.residue f n (rep p) p.1.1 : ZMod (b^p.1.1))

def Consistent (U : Layout a N K H Z) (f : ℕ → ℤ) (b n : ℕ) :=
  ∀ i ∈ U.tab.rows, ∀ k ∈ U.tab.rows, ∀ j ∈ Icc 1 K, U.tab.s i j = U.tab.s k j →
    U.residue f n i j ≡ U.residue f n k j [ZMOD (b:ℤ)^j]

theorem read (hi : i ∈ U.tab.rows) (hj : j ∈ Icc 1 K)
    (hn : Consistent U f b n) (hr : Consistent U f b r)
    (he : tape U f b n = tape U f b r) :
    contribution f (U.input n i+j) ≡ contribution f (U.input r i+j) [ZMOD (b:ℤ)^j] := by
  let p : ↥(slots U) := ⟨(j,U.tab.s i j),mem hi hj⟩
  have hh : rep p ∈ U.tab.rows ∧ U.tab.s (rep p) j = U.tab.s i j :=
    Classical.choose_spec (select p).2
  have hu : U.residue f n (rep p) j ≡ U.residue f r (rep p) j [ZMOD (b:ℤ)^j] := by
    rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff]
    exact congrFun he p
  have h := ((hn _ hh.1 i hi j hj hh.2).symm.trans hu).trans (hr _ hh.1 i hi j hj hh.2)
  simpa only [Layout.residue,sub_add_cancel] using h.add_right (U.offsetAt f i j)

variable (T : Experiment U f b X y)

include T in
theorem count : (K+1)^8*(slots U).card ≤ K*N := by
  unfold slots
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g:=fun _ => N) ?_).trans_eq ?_
  · exact fun j hj => (Nat.mul_le_mul_left _ card_image_le).trans (T.few j hj)
  · rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul]

include T in
theorem space (hk : b ≤ K) : b*K*(slots U).card < N := by
  have hh : 0 < K := by have := T.hb;omega
  have ht : K*(b*K) < (K+1)^8 := calc
    _ ≤ K^3 := by rw [show K^3=K*(K*K) by ring];gcongr
    _ < (K+1)^3 := by gcongr;omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  by_cases h : (slots U).card=0
  · simpa [h] using U.hN
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le K)
  rw [← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < (slots U).card)).trans_le (count T)

include T in
theorem tiny (hk : b ≤ K) [NeZero b] :
    Fintype.card ((p : ↥(slots U)) → ZMod (b^p.1.1)) < (U.tab.rows.powerset).card := by
  rw [card_powerset,T.full,Fintype.card_pi]
  refine lt_of_le_of_lt (Finset.prod_le_prod (g:=fun _ => 2^(b*K)) ?_) ?_
  · intro p _
    rw [ZMod.card,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le _).trans
      (Nat.pow_le_pow_right (by positivity) (mem_Icc.mp (select p).1).2)
  rw [prod_const,card_univ,Fintype.card_coe,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (space T hk)

end LambertVariation.Congruence.Experiment
