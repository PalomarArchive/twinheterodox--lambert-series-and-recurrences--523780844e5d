module

public import FormPrimes.Power.Mixed

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Modular Real UnitsPower

namespace Modular
variable {S : Finset ℕ} {A : Rules} {d : ℕ}

theorem omit_bound (h : Fit A S) (hd : 0 < d) :
    d.Coprime (packet (S \ d.primeFactors)) ∧
    vol A (S \ d.primeFactors) ≤ Sieve.penalty d * vol A S := by
  constructor
  · refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
    have ht := h.primes p hs
    exact (ht.coprime_iff_not_dvd.mpr fun e => hn (Nat.mem_primeFactors.mpr ⟨ht,e,hd.ne'⟩)).symm
  let U := S ∩ d.primeFactors
  have hu : 1 ≤ (2:ℝ)^U.card * vol A U := by
    rw [vol,← prod_const,← prod_mul_distrib]
    exact one_le_prod₀ fun p hp => by linarith [h.rate_le (mem_inter.mp hp).1]
  have hb : (2:ℝ)^U.card ≤ Sieve.penalty d := pow_le_pow_right₀ (by norm_num)
    (card_le_card inter_subset_right)
  have he : vol A (S \ d.primeFactors)*vol A U = vol A S := by
    unfold vol U
    have hd : Disjoint (S \ d.primeFactors) (S ∩ d.primeFactors) := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    rw [← prod_union hd,sdiff_union_inter]
  have hv := (h.sub (show S \ d.primeFactors ⊆ S from sdiff_subset)).vol_pos
  calc
    _ ≤ vol A (S \ d.primeFactors)*((2:ℝ)^U.card*vol A U) := le_mul_of_one_le_right hv.le hu
    _ = (2:ℝ)^U.card*vol A S := by rw [mul_left_comm,he]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb h.vol_pos.le

theorem packet_sub {T : Finset ℕ} (h : T ⊆ S) : packet T ∣ packet S :=
  prod_dvd_prod_of_subset _ _ _ h

theorem allow_sub {T : Finset ℕ} (h : T ⊆ S) (A : Rules) (n : ℕ) :
    allow A S n ≤ allow A T n := mark_le fun hh p hp => hh p (h hp)

end Modular

namespace Law
variable {ι : Type} {T : Finset ι} {y : ι → ℕ} {Q d D : ℕ} {F B t : ℝ}
  (u : Law T y Q F B) {A : Rules} {S : Finset ℕ} [NeZero d]

theorem reduced_test (h : Legal A S 1 t) (ht : 1 ≤ t) (hD : 0 < D) (a : ZMod d)
    (hy : ∀ v ∈ T, (y v).Coprime (packet S)) (hq : (packet S).Coprime Q)
    (hg : d.Coprime Q) (hr : d*exp (4096*t) ≤ F) :
    ∃ I : Finset Tone, (∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ F) ∧
      ∑ v ∈ T, mark ((y v:ZMod d) ∈ fiber D a) * allow A S (y v) ≤
      (∑ x ∈ I, Sieve.weight (8*D) d / d * toll d x.level * u.bound x) *
        (2*vol A S*T.card) := by
  have hs : S \ d.primeFactors ⊆ S := sdiff_subset
  obtain ⟨hd,hv⟩ := Modular.omit_bound h.fit (NeZero.pos d)
  obtain ⟨_,⟨H⟩⟩ := (stratified (h.sub hs) ht).2
  have hp := packet_sub hs
  obtain ⟨I,hI,he⟩ := u.mixed H (h.fit.sub hs) hD a
    (fun v hv => (hy v hv).of_dvd_right hp) (hq.of_dvd_left hp) hg hd hr
  refine ⟨I,hI,(sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (allow_sub hs A (y v)) (mark_nn _)).trans (he.trans ?_)⟩
  rw [← mul_assoc _ (2*vol A S)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  have hw : Sieve.weight (8*D) d = Sieve.weight (4*D) d*Sieve.penalty d := by
    unfold Sieve.weight Sieve.penalty
    rw [← mul_pow,show (8:ℝ)*D=4*D*2 by ring]
  rw [hw]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
      (by unfold Sieve.weight; positivity)) (toll_nn ..)) (u.nn _)) ?_
  apply le_of_eq
  ring

end Law

end PowerClasses
