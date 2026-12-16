module

public import LambertDigits.Bounds

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

def cutoff : ℕ := 30000^2+1

def boundary (n : ℕ) : ℝ :=
  if (n+1).Coprime 30 then 1/(30*((n:ℝ)+29971)) else 0

theorem boundary_nn (n : ℕ) : 0 ≤ boundary n := by
  unfold boundary
  split <;> positivity

theorem boundary_sum : ∑ i ∈ range 30, boundary i ≤ 1/110000 := by
  have hcard : ((range 30).filter (fun i => (i+1).Coprime 30)).card = 8 := by decide
  unfold boundary
  rw [← sum_filter]
  refine (sum_le_sum (g:=fun _ => 1/(30*29971:ℝ)) (fun i _ => ?_)).trans ?_
  · apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  · rw [sum_const,hcard,nsmul_eq_mul]
    norm_num

theorem square_weight (p : ℕ) :
    weight coeff (p^2) = if p.Prime then 1 / (p:ℝ)^2 else 0 := by
  have he : p^2 ∈ squares ↔ p.Prime := by
    constructor
    · rintro ⟨q,hq,he⟩
      have : q = p := Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) he
      exact this ▸ hq
    · exact fun h => ⟨p,h,rfl⟩
  by_cases h : p.Prime <;> simp [weight,coeff,selection,he,h]

theorem boundary_step (n : ℕ) :
    weight coeff ((n+30001)^2) ≤ boundary n - boundary (n+30) := by
  rw [square_weight,boundary,boundary,show n+30+1 = n+1+30 by omega]
  simp only [Nat.coprime_add_self_left]
  have h : (n+30001).Prime → (n+1).Coprime 30 := by
    intro hp
    have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<30)
      (show 30<n+30001 by omega))
    rwa [show n+30001=n+1+30*1000 by omega,Nat.coprime_add_mul_left_left] at hc
  by_cases hh : (n+1).Coprime 30
  · rw [ite_eq_left hh,ite_eq_left hh]
    refine le_trans (b:=(1:ℝ)/(↑(n+30001:ℕ))^2) ?_ ?_
    · split
      · exact le_rfl
      · positivity
    push_cast
    rw [show (n:ℝ)+30+29971 = n+30001 by ring]
    field_simp
    linarith
  · simp [hh,mt h hh]

theorem prime_tail : (∑' d, weight coeff (d+cutoff)) ≤ 1/110000 := by
  let f := fun i : ℕ => (i+30001)^2-cutoff
  have hh : ∀ i : ℕ, f i+cutoff = (i+30001)^2 := by
    intro i
    exact Nat.sub_add_cancel (Nat.pow_lt_pow_left (show 30000 < i+30001 by omega)
      (by decide : (2:ℕ) ≠ 0))
  have hi : Function.Injective f := by
    intro i j h
    have he : (i+30001)^2 = (j+30001)^2 := by rw [← hh,← hh,h]
    exact Nat.add_right_cancel (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) he)
  have hs : Function.support (fun d => weight coeff (d+cutoff)) ⊆ Set.range f := by
    intro d hd
    have hm : d+cutoff ∈ squares := by
      by_contra h
      exact hd (by simp [weight,coeff,selection,h])
    obtain ⟨p,_,hp⟩ := hm
    have hv : 30000 < p := by unfold cutoff at hp; nlinarith
    refine ⟨p-30001,?_⟩
    apply Nat.add_right_cancel (m:=cutoff)
    rw [hh,Nat.sub_add_cancel hv]
    exact hp
  rw [← hi.tsum_eq hs]
  apply Real.tsum_le_of_sum_range_le (fun _ => wt_nonneg _)
  intro n
  refine (sum_le_sum (g:=fun i => boundary i - boundary (i+30))
    (fun i _ => by rw [hh]; exact boundary_step i)).trans ?_
  have he := sum_range_add boundary 30 n
  rw [add_comm 30 n, sum_range_add boundary n 30] at he
  rw [sum_sub_distrib]
  simp_rw [add_comm _ 30]
  linarith [boundary_sum,sum_nonneg (s:=range 30) (fun i _ => boundary_nn (n+i))]

end Digits
end LambertDigits
