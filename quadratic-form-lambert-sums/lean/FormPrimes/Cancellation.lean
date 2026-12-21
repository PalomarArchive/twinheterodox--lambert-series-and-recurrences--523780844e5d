module

public import FormPrimes.Combos

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

open Filter PowerClasses

variable {ι : Type} {s : Finset ι} {j : ι → ℕ} {b : ℕ}
  {A B : ι → ℕ → Bool} {c : ι → ℚ}

theorem Frequent.mono {P Q : ℕ → Prop} (h : Frequent P)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → P p → Q p) : Frequent Q := by
  obtain ⟨ρ,hρ,hz⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨ρ,hρ,?_⟩
  apply (hz.and_eventually (eventually_ge_atTop (N:ℝ))).mono
  rintro Z ⟨h1,h2⟩
  refine h1.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro p hp
  obtain ⟨hw,hh⟩ := mem_filter.mp hp
  obtain ⟨hpr,hl,_⟩ := inWindow hw
  exact mem_filter.mpr ⟨hw,hN p (Nat.cast_le.mp (h2.trans hl)) hpr hh⟩

def Common (s : Finset ι) (A : ι → ℕ → Bool) :=
  Frequent (fun p => ∀ i ∈ s, ∀ n : ℕ, 0 < n → A i (p^2*n) = A i n)

theorem group_repeat (hh : Common s A) (hj : ∀ i ∈ s, 0 < j i) (d : ι → ℤ) :
    Frequent (Repeats (grouped s j d A) 2) := by
  apply Frequent.mono hh
  filter_upwards [eventually_gt_atTop (s.sup j)] with p hp
  intro hpr h n hn
  apply sum_congr rfl
  intro i hi
  have hk := hj i hi
  have hl := (le_sup (f:=j) hi).trans_lt hp
  have hc : (j i).Coprime (p^2) :=
    (hpr.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr hl) (Nat.le_of_dvd hk hd))).symm.pow_right _
  unfold dil
  simp only [hc.dvd_mul_left]
  by_cases he : j i ∣ n
  · have hq := Nat.div_pos (Nat.le_of_dvd hn he) hk
    have hp' := Nat.mul_pos (pow_pos hpr.pos 2) hq
    simp [he,Nat.mul_div_assoc _ he,digit,h i hi _ hq,hq.ne',hp'.ne']
  simp [he]

theorem rational_effect (hb : 2 ≤ b) (hq : searchFor b 2) (hh : Common s A)
    (hj : ∀ i ∈ s, 0 < j i) (he : ∀ i ∈ s, Sparse fun n => B i n ≠ A i n)
    (h : RatVal (combination b s j c B)) :
    (∀ᶠ n in atTop, weight s j c B n = 0) ∧ ∀ n, 0 < n → weight s j c A n = 0 := by
  obtain ⟨D,d,hD,hd⟩ := clear s c
  have hs := grouped_series hb hj hd B
  obtain ⟨hf,hw⟩ := FormPrimes.rigidity (by decide : 0 < 2) (group_repeat hh hj d)
    (grouped_sparse he j d) hq hs.1 (hs.rat ((scaled_rat hD).mpr h))
  have hm (C : ι → ℕ → Bool) {n : ℕ} (hn : 0 < n) (hz : grouped s j d C n = 0) :
      weight s j c C n = 0 := by
    apply (mul_eq_zero.mp (show (D:ℚ) * weight s j c C n = 0 by
      rw [← grouped_eq hj hd C hn,hz,Int.cast_zero])).resolve_left (by positivity)
  refine ⟨?_,fun n hn => hm A hn (hw n hn)⟩
  obtain ⟨N,hN⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact hm B (by omega) (by_contra fun h0 => (not_le.mpr hn) (hN h0))

theorem rational_of_eventual (hb : 2 ≤ b) (hj : ∀ i ∈ s, 0 < j i)
    (he : ∀ᶠ n in atTop, weight s j c A n = 0) : RatVal (combination b s j c A) := by
  obtain ⟨D,d,hD,hd⟩ := clear s c
  apply (scaled_rat hD).mp
  apply support_rat (grouped_series hb hj hd A)
  filter_upwards [he,eventually_gt_atTop 0] with n hn hp
  have he' := grouped_eq hj hd A hp
  rw [hn,mul_zero] at he'
  exact_mod_cast he'

theorem zero_of_weight (hb : 2 ≤ b) (hj : ∀ i ∈ s, 0 < j i)
    (he : ∀ n, 0 < n → weight s j c A n = 0) : combination b s j c A = 0 := by
  obtain ⟨D,d,hD,hd⟩ := clear s c
  apply (mul_eq_zero.mp (show (D:ℝ) * combination b s j c A = 0 from ?_)).resolve_left
    (by positivity)
  rw [← (grouped_series hb hj hd A).2.tsum_eq]
  refine (tsum_congr (g:=fun _ : ℕ => (0:ℝ)) ?_).trans tsum_zero
  intro n
  by_cases hn : 0 < n
  · have he' := grouped_eq hj hd A hn
    rw [he n hn,mul_zero] at he'
    have ht : grouped s j d A n = 0 := by exact_mod_cast he'
    simp [ht]
  simp [Nat.eq_zero_of_not_pos hn]
end FormPrimes
