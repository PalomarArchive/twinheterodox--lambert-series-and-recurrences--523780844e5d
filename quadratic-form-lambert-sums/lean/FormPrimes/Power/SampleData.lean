module

public import FormPrimes.Power.Coefficients

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Pattern
open Real Draws
variable {D m n J H t v L W k h r : ℕ} {P S U : Finset ℕ} {Z F B C : ℝ}
  (A : Pattern D m n J H t v)

theorem conditions (hs : S ⊆ window Z) (hp : P ⊆ window Z)
    (hx : exp A.time < Z) (hb : 0 < B) (hB : (8*B)^2 ≤ A.L)
    (hF : (W:ℝ)^2*exp (4096*A.time) ≤ F) (hL : log ((W:ℝ)^2) ≤ (A.L:ℝ)^2*A.time)
    (hW : 2 ≤ W) :
    A.screen.Conditions (slice P k (grid S n) h) result (grid S n) W F B := by
  have he (p : ℕ) (h : p ∈ A.screen.primes) (q : ℕ) (hq : q ∈ window Z) :
      p.Coprime q := by
    obtain ⟨pp,_,hl,_⟩ := A.screen.spec h
    have hh := inWindow hq
    exact pp.coprime_iff_not_dvd.mpr (fun hd => (hl.trans_lt (hx.trans_le hh.2.1)).ne
      (congrArg Nat.cast ((Nat.prime_dvd_prime_iff_eq pp hh.1).mp hd)))
  refine ⟨fun y _ => Nat.coprime_prod_right_iff.mpr ?_,Nat.coprime_prod_left_iff.mpr ?_,
    hB,hb,hF,hL,hW⟩
  · intro p h
    exact Nat.coprime_prod_left_iff.mpr (fun i _ => (he p h _ (hp (y i).property)).symm)
  intro p h
  exact Nat.coprime_prod_right_iff.mpr fun q hq => (he p h _ (hs hq)).pow_right _

theorem data {R : Assignment m J S} (hm : m ≤ J) (hZ : H < Z)
    (hp : U ⊆ window Z) (hv : PrimeProduct U v)
    (hc : ∀ s, PrimeProduct U (A.coef s))
    (hclear : ∀ s, ∀ p ∈ U, p ∣ A.coef s → clearAt m J (n*J) H v p)
    (hu : ∀ p ∈ P, Nat.Prime p ∧ clearAt m J (n*J) H v p)
    (hz : ∀ u ∈ slice P k (grid S n) h, ∀ s, m ≤ A.z s (result u))
    (hfit : ∀ u ∈ slice P k (grid S n) h, ∀ s, R.fits n (A.z s (result u)) v H)
    (hsize : ∀ u ∈ slice P k (grid S n) h, A.Sized (result u) L)
    (hW : L ≤ W^r)
    (hl : Law.LiftBound D C) (hw : exp 18 ≤ room J) (hf : (A.L:ℝ) ≤ room J)
    (hb : B ≤ room J) (hC : C ≤ room J) (ht : Tolerates D r J)
    (ht' : (t.divisors.card:ℝ) ≤ room J) :
    A.screen.TailData (slice P k (grid S n) h) result (grid S n) W J r (tail m J) B C := by
  have starts (x i) (hx : tail m J x i) : J < i := by
    rcases hx with g|⟨_,_,g⟩ <;> omega
  refine ⟨hl,hw,hf,hb,hC,ht,fun x _ i _ hx => starts x i hx,?_,?_,?_,?_⟩
  · intro x hx i hi hh u _
    obtain ⟨hj,he⟩ := idx.mp hx
    refine Nat.coprime_prod_left_iff.mpr fun l _ =>
      (hu _ (u l).property).1.coprime_iff_not_dvd.mpr fun hd => ?_
    exact (hu _ (u l).property).2 _ _ _ hj he (starts _ _ hh) (mem_Icc.mp hi).2
      (Int.natCast_dvd.mpr hd)
  · rintro ⟨s,j,e⟩ hx i hi hh u hu
    exact A.free _ (hz u hu s) (hfit u hu s) (idx.mp hx).1 (idx.mp hx).2 (mem_Icc.mp hi).2 hh
  · intro x hx i hi hh
    exact le_trans (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd A.start.ne'
      (A.content hm hZ hp hv hc hclear hx (starts _ _ hh) (mem_Icc.mp hi).2)))) ht'
  rintro ⟨s,j,e⟩ hx i hi _ u hu
  rw [← Int.natAbs_pos,show A.screen.row = A.row by rfl,A.abs_value s (hz u hu s)]
  exact ⟨Nat.add_pos_right _ (mem_Icc.mp hi).1,
    (Nat.add_le_add_left (mem_Icc.mp hi).2 _).trans
      ((hsize u hu s _ (idx.mp hx).1 _ (idx.mp hx).2).trans hW)⟩

end Modular.Pattern

end PowerClasses
