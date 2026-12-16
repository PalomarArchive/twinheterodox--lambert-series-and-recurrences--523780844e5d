module

public import LambertDigits.Sampling

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

theorem lt_denom {i d : ℕ} (hi : i < d) (hd : 2 ≤ d) :
    2^i < 2^d-1 := by
  have a := Nat.pow_le_pow_right (show 0 < 2 by decide) (show i ≤ d-1 by omega)
  have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ d-1 by omega)
  have c : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  omega

theorem shift_last {d j : ℕ} (hd : 14 ≤ d) (hj : j < 14) :
    shift d (d-14+j) = 2^j := by
  rw [shift,show 14+(d-14+j)=d+j by omega,pow_add]
  have h := lt_denom (show j < d by omega) (show 2 ≤ d by omega)
  have hpos : 0 < 2^d-1 := (Nat.zero_le _).trans_lt h
  conv => lhs; lhs; lhs; rw [show 2^d=2^d-1+1 by omega]
  rw [add_mul,one_mul,add_comm,Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt h,zero_add]

theorem shift_initial {d i : ℕ} (hi : i < d-14) : shift d i = 0 := by
  exact Nat.div_eq_of_lt (lt_denom (show 14+i < d by omega) (by omega))

theorem spread_large {d : ℕ} (hd : 14 ≤ d) (f : ℕ → ℕ) (x : ℕ) :
    spread d (shift d) f x = (d-14)*f x + bitStep 14 f x := by
  rw [spread]
  conv => lhs; arg 1; rw [← Nat.sub_add_cancel hd]
  rw [sum_range_add]
  congr 1
  · trans ∑ _i ∈ range (d-14), f x
    · exact sum_congr rfl fun i hi => by rw [shift_initial (mem_range.mp hi),add_zero]
    · simp
  · unfold bitStep spread
    apply sum_congr rfl
    intro i hi
    rw [shift_last hd (mem_range.mp hi)]

def via (a : Packet) (f : ℕ → ℕ) (x : ℕ) :=
  weigh a (fun j => (bitStep 14)^[j] f x)

theorem weigh_mono (a : Packet) {f g : ℕ → ℕ} (h : ∀ i < 8, f i ≤ g i) :
    weigh a f ≤ weigh a g := by
  unfold weigh
  gcongr <;> apply h <;> decide

theorem via_spread (a : Packet) (f : ℕ → ℕ) (x : ℕ) :
    bitStep 14 (via a f) x = via a (bitStep 14 f) x := by
  change (∑ i ∈ range 14, via a f (x + 2^i)) = _
  have ht (j : ℕ) : (bitStep 14)^[j] (bitStep 14 f) x =
      ∑ i ∈ range 14, (bitStep 14)^[j] f (x+2^i) := by
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']
    rfl
  simp only [via,weigh,ht,sum_add_distrib,← mul_sum]

theorem via_iter (a : Packet) (f : ℕ → ℕ) (i : ℕ) :
    (bitStep 14)^[i] (via a f) = via a ((bitStep 14)^[i] f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact funext (via_spread _ _)

theorem cross_bound (a b : Packet) (f : ℕ → ℕ) :
    weigh (cross a b) f ≤ weigh a (fun i => weigh b (fun j => f (j+i))) := by
  simp only [weigh,cross,Nat.reduceAdd]
  ring_nf
  omega

theorem via_cross (a b : Packet) (f : ℕ → ℕ) (x : ℕ) :
    via (cross a b) f x ≤ via a (via b f) x := by
  refine (cross_bound a b (fun j => (bitStep 14)^[j] f x)).trans_eq ?_
  unfold via
  apply congrArg (weigh a)
  funext i
  change _ = (bitStep 14)^[i] (via b f) x
  rw [via_iter,via]
  simp only [Function.iterate_add_apply]

end Digits
end LambertDigits
