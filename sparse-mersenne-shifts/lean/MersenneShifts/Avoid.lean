module
public import MersenneShifts.ManyPrimes
public import MersenneShifts.Trace
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {j p q D L C T M i a b n : ℕ} {S : Finset ℕ}

def Risk (j D i p : ℕ) := ∃ k, 1 ≤ k ∧ k ≠ p ∧ p*j ≤ k*i ∧ k*i ≤ p*j+D

theorem Risk.small (h : Risk j D i p) (hi : j ≤ i) (hd : D < j) :
    ∃ k, 1 ≤ k ∧ k < p ∧ p*j ≤ k*i ∧ k*i ≤ p*j+D := by
  obtain ⟨k,hk,hne,hl,hu⟩ := h
  refine ⟨k,hk,?_,hl,hu⟩
  by_contra! h
  have := Nat.mul_le_mul (show p+1 ≤ k by omega) hi
  rw [Nat.succ_mul p] at this
  omega

theorem cross (hl : p*j ≤ a*i) (hu : b*i ≤ q*j+D) (hd : a*D < j) : p*b ≤ q*a := by
  have hl' := Nat.mul_le_mul_right b hl
  have hu' := Nat.mul_le_mul_right a hu
  rw [mul_right_comm p j b, mul_right_comm a i b, mul_comm a b] at hl'
  rw [add_mul, mul_right_comm q j a, mul_right_comm b i a, mul_comm D a] at hu'
  by_contra! hh
  have := Nat.mul_le_mul_right j hh
  rw [Nat.succ_mul (q*a)] at this
  omega

theorem Risk.unique (hp : p.Prime) (hq : q.Prime) (hp' : p ≤ C) (hq' : q ≤ C)
    (hd : C*D < j) (hi : j ≤ i) (h1 : Risk j D i p) (h2 : Risk j D i q) : p = q := by
  have h := (Nat.le_mul_of_pos_left D (hp.pos.trans_le hp')).trans_lt hd
  obtain ⟨a,ha,ha',hl,hu⟩ := h1.small hi h
  obtain ⟨b,hb,hb',hl',hu'⟩ := h2.small hi h
  have he := le_antisymm (cross hl hu' ((Nat.mul_le_mul_right D (ha'.le.trans hp')).trans_lt hd))
    (cross hl' hu ((Nat.mul_le_mul_right D (hb'.le.trans hq')).trans_lt hd))
  rcases hp.dvd_mul.mp (show p ∣ q*a from ⟨b,he.symm⟩) with h|h
  · exact (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
  have := Nat.le_of_dvd ha h
  omega

/-- Choose a prime whose multiple lies a whole j inside both ends of
the block, and cannot lie just below an unwanted multiple of any change. -/
theorem avoid (hj : 0 < j) (hn : 2^256*j ≤ T) (ht : 2*T ≤ C*j)
    (hs : S.card ≤ 550) (hS : ∀ i ∈ S, j ≤ i) (hd : C*D < j) :
    ∃ p, p.Prime ∧ 3 ≤ p ∧ p ≤ C ∧ T < p*j ∧ p*j+j ≤ 2*T ∧
      ∀ i ∈ S, ¬ Risk j D i p := by
  classical
  let n := T/j
  have hn' : 2^256 ≤ n := (Nat.le_div_iff_mul_le hj).mpr hn
  have hbig : 4 ≤ n := (by decide : 4 ≤ (2:ℕ)^256).trans hn'
  have h1 : n*j ≤ T := Nat.div_mul_le_self _ _
  have h2 : T < j*(n+1) := Nat.lt_mul_div_succ _ hj
  have h3 : 2*n ≤ C := by
    apply Nat.le_of_mul_le_mul_right _ hj
    rw [mul_assoc]
    omega
  let P := candidates n \ ({n+1,2*n} : Finset ℕ)
  have hp : ∀ p ∈ P, p.Prime ∧ n+1 < p ∧ p < 2*n ∧ p ≤ C := by
    intro p h
    simp only [P,mem_sdiff,candidates,mem_filter,mem_range,mem_insert,mem_singleton] at h
    exact ⟨h.1.2.1,by omega,by omega,by omega⟩
  have hp' : S.card < P.card := by
    have := many hn'
    have h4 : (candidates n).card ≤ P.card + ({n+1,2*n} : Finset ℕ).card := card_le_card_sdiff_add_card
    have h5 : ({n+1,2*n} : Finset ℕ).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    omega
  by_contra! bad
  have hf (p : P) : ∃ i : S, Risk j D i p.val := by
    obtain ⟨hpr,hpl,hpu,hpc⟩ := hp p.val p.property
    have hh := Nat.mul_le_mul_right j hpu
    rw [Nat.succ_mul p.val,mul_assoc] at hh
    have hlo := Nat.mul_lt_mul_of_pos_right hpl hj
    rw [mul_comm j] at h2
    obtain ⟨i,hi,he⟩ := bad p.val hpr (by omega) hpc (by omega) (by omega)
    exact ⟨⟨i,hi⟩,he⟩
  choose f hf' using hf
  have hinj : Function.Injective f := by
    intro a b he
    obtain ⟨hpa,_,_,ha⟩ := hp a a.property
    obtain ⟨hpb,_,_,hb⟩ := hp b b.property
    have hfa := hf' a
    rw [he] at hfa
    exact Subtype.ext (Risk.unique hpa hpb ha hb hd (hS _ (f b).property) hfa (hf' b))
  have := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at this
  omega

end MersenneShifts.Stages.Binary
