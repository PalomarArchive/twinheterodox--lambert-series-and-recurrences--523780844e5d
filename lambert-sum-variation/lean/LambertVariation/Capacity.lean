module

public import LambertVariation.Slots

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence.Experiment
open Finset Real Sieve Walk Filter Regime
open scoped Classical

variable {R : Regime} {b d N H Z x n : ℕ} {f : ℕ → ℤ} {X y : ℝ}
  {S : Source R f} {C : Supply S b d} {U : Layout S.a N (8*d) H Z}
  {A : Sequence b f} {E : Finset ℕ} {v : ℕ → ℕ}
variable (T : Experiment U f b X y)

def Received (U : Layout S.a N (8*d) H Z) (A : Sequence b f) (I : Finset ℕ) (n : ℕ) :=
  Consistent U f b n ∧ ∀ i ∈ U.tab.rows, Report A d (i ∈ I) (U.input n i)

include T in
theorem impossible (hk : b ≤ 8*d) (h : ∀ I : ↥U.tab.rows.powerset, ∃ n, Received U A I n) :
    False := by
  have : NeZero b := ⟨by have := T.hb;omega⟩
  choose trial ht using h
  let encode := fun I => tape U f b (trial I)
  have hinj : Function.Injective encode := by
    intro I J he
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ U.tab.rows
    · apply ((ht I).2 _ hi).equal ((ht J).2 _ hi)
      exact fun j hj => read hi hj (ht I).1 (ht J).1 he
    simp [show i ∉ I.val from fun hh => hi (mem_powerset.mp I.property hh),
      show i ∉ J.val from fun hh => hi (mem_powerset.mp J.property hh)]
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe] at hcard
  exact (tiny T hk).not_ge hcard

theorem receive (s : Setting A C N H) (I : Finset ℕ)
    (hE : ∀ z, R.ready x C.k E z → ¬ S.stop b C.t d z)
    (hv : ∀ i ∈ U.tab.rows, Suitable E (R.low x) (v i) ∧ S.reach b C.t d (v i))
    {B : Assignment U.tab Z C.t} (J : Frame U B)
    (he : ∀ i ∈ U.tab.rows, B.v i = if i ∈ I then v i else 1)
    (hl : R.low x ≤ J.cut) (hu : ∀ z ≤ 100000*J.τ, R.room x C.k z)
    (ha : N*(E.card*(5*exp (-J.cut))) ≤ 1/8)
    (hb : cheap S.a N (8*d) H y)
    (hs : ∀ i ∈ U.tab.rows, ∀ j ∈ Icc 1 (8*d), U.tab.s i j ≤ 2*J.P.R)
    (hy : 3*y ≤ J.cut) (hw : 3*(U.W B:ℝ) ≤ exp J.cut) (hz : 256*√J.τ ≤ y)
    (hx : ∀ j ∈ Icc 1 (8*d), (T.q j:ℝ)*(3*J.P.R) ≤ X) :
    ∃ n, Received U A I n := by
  obtain ⟨r,hr⟩ := U.place B J.fits
  obtain ⟨n,hn,hn'⟩ := J.choose hr E ha (T.loss J hr hb hs hy hw hz)
  refine ⟨n,?_,fun i hi => J.decode (bit:=i ∈ I) s hr hi hn hE hl hu (hv i hi).1 (hv i hi).2 ?_⟩
  intro i hi k hk j hj hh
  refine T.agree J hr hn.picked hn' hi hk hj ?_ hh
  have h1 : n < J.P.R := ((J.draw r).mem.mp hn.picked).1
  have h2 := hs i hi j hj
  have h3 : n+U.tab.s i j ≤ 3*J.P.R := by omega
  exact le_trans (by exact_mod_cast Nat.mul_le_mul_left (T.q j) h3) (hx j hj)

  rw [he i hi];split <;> simp_all
end LambertVariation.Congruence.Experiment
