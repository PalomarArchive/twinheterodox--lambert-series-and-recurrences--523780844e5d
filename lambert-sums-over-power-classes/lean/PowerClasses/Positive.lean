module

public import PowerClasses.Grouping

@[expose] public section
noncomputable section
namespace PowerClasses
open Filter Finset
open scoped Classical

variable {b r : ℕ} {c d a : ℕ → ℤ} {A B : ℕ → Bool} {s t : Finset ℕ}

theorem cancel_mix (hs : ∀ j ∈ s, 0 < j) (ha : ∃ n, 0 < n ∧ a n ≠ 0)
    (hz : ∀ n, 0 < n → mix s c a n = 0) : ∀ j ∈ s, c j = 0 := by
  by_contra! hn
  let y := Nat.find ha
  obtain ⟨hy,hay⟩ := Nat.find_spec ha
  let x := Nat.find hn
  obtain ⟨hx,hcx⟩ := Nat.find_spec hn
  have hp : 0 < x := hs x hx
  have hv : 0 < x*y := Nat.mul_pos hp hy
  have he := hz _ hv
  unfold mix at he
  rw [sum_eq_single_of_mem x hx] at he
  · simp [dil,hp,hay,y] at he;exact hcx he
  intro j hj hne
  by_cases h : c j = 0
  · simp [h]
  have hj' : x < j := lt_of_le_of_ne (Nat.find_min' hn ⟨hj,h⟩) hne.symm
  unfold dil
  split
  next hd =>
    have hu := Nat.div_pos (Nat.le_of_dvd hv hd) (hs j hj)
    have hl : x*y/j < y := (Nat.div_lt_iff_lt_mul (hs j hj)).mpr
      (by rw [mul_comm y];exact Nat.mul_lt_mul_of_pos_right hj' hy)
    have hh : a (x*y/j) = 0 := by
      by_contra hh
      exact Nat.find_min ha hl ⟨hu,hh⟩
    rw [hh,mul_zero]
  exact mul_zero _

theorem positive_powers (hb : 2 ≤ b) (hr : 0 < r) (hq : searchFor b r)
    (ha : Classes A r) (he : Sparse fun n => B n ≠ A n) : Positive b B := by
  intro s c hs hv
  have hm : Relates b B s ∅ c 0 := by simpa [Relates,dot] using hv
  have hz := (group_rigid hb hr hq ha he hs (by simp) hm).2
  obtain ⟨n,hn,ht⟩ := ha.1
  exact cancel_mix (a:=digit A) hs ⟨n,hn,by simp [digit,hn.ne',ht]⟩
    (by simpa [group,mix] using hz)

theorem from_old (hb : 2 ≤ b) (hr : 0 < r) (hq : searchFor b r)
    (ha : Classes A r) (he : Sparse fun n => B n ≠ A n) (hj : Joint b A) : Joint b B := by
  intro s t c d hs ht hv
  have hz := (group_rigid hb hr hq ha he hs ht hv).2
  apply hj s t c d hs ht
  refine ⟨0,?_⟩
  rw [← (group_series hb hs ht c d A).val,Rat.cast_zero]
  unfold value
  rw [← tsum_zero (β:=ℕ)]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  simp [hz n h]

theorem positive_of_neg_zero (hv : Relates b A s t c d) (hp : Positive b A)
    (hs : ∀ i ∈ s, 0 < i) (h : ∀ i ∈ t, d i = 0) :
    (∀ i ∈ s, c i = 0) ∧ ∀ i ∈ t, d i = 0 := by
  have he : dot t d (minus b A) = 0 := sum_eq_zero (fun i hi => by simp [h i hi])
  rw [Relates,he,add_zero] at hv
  exact ⟨hp s c hs hv,h⟩

end PowerClasses
