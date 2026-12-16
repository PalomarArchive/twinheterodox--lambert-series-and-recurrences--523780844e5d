module

public import LambertDigits.Increments

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

structure Correct (P : Finset ℕ) (a : Packet) : Prop where
  primes : valid P
  volume : period P = a.size
  lower : ∀ f x, via a f x ≤ draw P f x

variable {P Q : Finset ℕ} {a b : Packet}

theorem weigh_empty (g : ℕ → ℕ) : weigh emptyPack g = g 0 := by
  simp [weigh,emptyPack]

theorem weigh_one (p : ℕ) (g : ℕ → ℕ) :
    weigh (onePack p) g = (p^2-14)*g 0+g 1 := by
  simp [weigh,onePack,pow_two]

theorem correct_empty : Correct ∅ emptyPack := by
  refine ⟨by simp [valid],by simp [period,emptyPack],?_⟩
  intro f x
  rw [via,weigh_empty,Function.iterate_zero_apply]
  simp [draw,spread,offset,period]

theorem correct_one {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) : Correct {p} (onePack p) := by
  refine ⟨by simpa [valid] using hp,by simp [period,onePack,pow_two],?_⟩
  intro f x
  rw [draw_one,spread_large (by nlinarith : 14 ≤ p^2)]
  rw [via,weigh_one,Function.iterate_zero_apply,Function.iterate_one]

theorem Correct.trivial (c : Correct P a) (h : a.size = 1) : P = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hd : p^2 ∣ period P := dvd_prod_of_mem (fun i => i^2) hp
  rw [c.volume,h] at hd
  have he := Nat.eq_one_of_dvd_one hd
  nlinarith [(c.primes p hp).two_le]

theorem step_mono {f g : ℕ → ℕ} (he : ∀ i, f i ≤ g i) (j x : ℕ) :
    (bitStep 14)^[j] f x ≤ (bitStep 14)^[j] g x := by
  induction j generalizing x with
  | zero => exact he x
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    unfold bitStep spread
    apply sum_le_sum
    intro i _
    exact ih (x+2^i)

theorem Correct.join (c : Correct P a) (d : Correct Q b) (h : Disjoint P Q) :
    Correct (P ∪ Q) (joinPack a b) := by
  unfold joinPack
  split
  next ha => rw [c.trivial ha,empty_union]; exact d
  split
  next hb => rw [d.trivial hb,union_empty]; exact c
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact (mem_union.mp hp).elim (c.primes p) (d.primes p)
  · change period (P ∪ Q) = a.size*b.size
    rw [← c.volume,← d.volume]
    exact prod_union h
  intro f x
  rw [draw_split c.primes d.primes h]
  refine (via_cross a b f x).trans (le_trans ?_ (c.lower (draw Q f) x))
  exact weigh_mono a (f:=fun j => (bitStep 14)^[j] (via b f) x) (g:=fun j => (bitStep 14)^[j] (draw Q f) x) (fun i _ => step_mono (d.lower f) i x)

def primes := (range 30001).filter Nat.Prime

def large := (Ico 5 30001).filter Nat.Prime

theorem small_pair (f : ℕ → ℕ) :
    draw {3,2} f = small f := by
  have h : valid {3} := by simp [valid,Nat.prime_three]
  have h' : valid {2} := by simp [valid,Nat.prime_two]
  rw [show ({3,2} : Finset ℕ)={3} ∪ {2} by decide,draw_split h h' (by decide),
      draw_one,draw_one]
  rfl

theorem prime_union : primes = large ∪ {3,2} := by
  ext i
  simp only [primes,large,mem_filter,mem_range,mem_Ico,mem_union,mem_insert,mem_singleton]
  by_cases h : i < 5
  · interval_cases i <;> decide
  simp [show 5 ≤ i by omega,show i ≠ 3 by omega,show i ≠ 2 by omega]

theorem prime_offsets (c : Correct large combined) (u : Bool) :
    computed u ≤ draw primes (score u) 0 := by
  have hv : valid {3,2} := by simp [valid,Nat.prime_three,Nat.prime_two]
  have hd : Disjoint large {3,2} := by
    simp only [disjoint_left,large,mem_filter,mem_Ico,mem_insert,mem_singleton]
    omega
  rw [prime_union,draw_split c.primes hv hd,small_pair]
  refine le_trans ?_ (c.lower (small (score u)) 0)
  exact weigh_mono combined (f:=fun j => (numbers u).getD j 0)
    (g:=fun j => profile u j 0) fun i hi => (profile_value u i hi).symm.le

end Digits
end LambertDigits
