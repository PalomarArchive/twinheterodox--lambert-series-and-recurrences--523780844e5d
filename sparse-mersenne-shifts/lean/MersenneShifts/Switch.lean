module
public import MersenneShifts.Backup
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

variable {x : ℝ} {u v w : Word} {m n t q : ℕ}

/-- Eligibility only concerns the portion before the changed digit.
Later decisions in the original expansion are discarded. -/
structure Eligible (x : ℝ) (u : Word) (t : ℕ) : Prop where
  size : 5 ≤ t
  selected : u t = 1
  fits : FitsTail x u t
  valid : ∀ i ≤ t, u i = 0 ∨ (1 ≤ u i ∧ u i < 2 ^ i)
  alphabet : ∀ i ≤ t, u i = 0 ∨ u i = 1 ∨ u i = 4
  spaced : ∀ i j : ℕ, i < j → j ≤ t → 1 < u i → 1 < u j → 2*i ≤ j+2
  prior : ∀ i < t, 1 < u i → 2*i ≤ t+2

theorem switched (h : Eligible x u t) (hp : Plain (replaceLast u t) w t n)
    (ht : t ≤ n) (hn : 2*t ≤ n+4) (hw : FitsTail x w n) :
    Ready x w n ∧ count w n ≤ count u t + 1 := by
  have he (i : ℕ) (hi : i < t) : w i = u i := by
    rw [hp.1 i hi.le]; simp [replaceLast,hi.ne]
  have h4 : w t = 4 := by rw [hp.1 t le_rfl]; simp [replaceLast]
  have hb (i : ℕ) (hi : i ≤ n) (hc : 1 < w i) : i ≤ t := by
    by_contra! hn'
    rcases hp.2 i hn' hi with e|e <;> linarith
  have h5 := h.size
  refine ⟨⟨?_,?_,?_,?_,hw.1,hw.2⟩,?_⟩
  · intro i hi
    rcases lt_trichotomy i t with hl|rfl|hl
    · rw [he i hl]; exact h.valid _ hl.le
    · rw [h4]
      have : (2:ℝ)^5 ≤ 2^i := pow_le_pow_right₀ (by norm_num) h5
      exact Or.inr ⟨by norm_num,by linarith⟩
    · rcases hp.2 i hl hi with e|e
      · exact Or.inl e
      · rw [e]; exact Or.inr ⟨le_rfl,one_lt_pow₀ (by norm_num) (by omega)⟩
  · intro i hi
    rcases lt_trichotomy i t with hl|rfl|hl
    · rw [he i hl]; exact h.alphabet _ hl.le
    · exact Or.inr (.inr h4)
    · exact (hp.2 i hl hi).imp_right Or.inl
  · intro i j hij hj h1 h2
    have hjt := hb j hj h2
    rw [he i (by omega)] at h1
    rcases eq_or_lt_of_le hjt with rfl|hl
    · exact h.prior i hij h1
    · rw [he j hl] at h2
      exact h.spaced i j hij hl.le h1 h2
  · intro i hi hc
    have := hb i hi hc
    omega
  · let S := (Finset.range (t+1)).filter (fun i => 1 < u i)
    apply le_trans _ (show (insert t S).card ≤ S.card + 1 from Finset.card_insert_le _ _)
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hi
    have ht' := hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hc
    rcases eq_or_lt_of_le ht' with rfl|hl
    · exact Finset.mem_insert_self _ _
    rw [he i hl] at hc
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hc⟩)

theorem standard_last (h : Ready x (standard u m) (2*(m+1))) (hm : 5 ≤ m)
    (ht : 2*(m+1) ≤ t) (hv : Plain (standard u m) v (2*(m+1)) t)
    (hl : v t = 1) (hx : FitsTail x v t) : Eligible x v t := by
  obtain ⟨hr,_⟩ := plain_ready h hv ht hx
  refine ⟨by omega,hl,hx,hr.valid,hr.alphabet,hr.spaced,?_⟩
  intro i hi hc
  by_cases he : i ≤ 2*(m+1)
  · rw [hv.1 i he] at hc
    by_cases hh : i ≤ m+2
    · omega
    rw [show standard u m i = 1 by unfold standard; split_ifs <;> first | omega | rfl] at hc
    linarith
  rcases hv.2 i (by omega) hi.le with e|e <;> linarith

/-- Two feasible starting words, equal through t except for the choice at t.
Both words end with the right to start another block after the next failure. -/
theorem fork (h : Ready x u m) (hm : 5 ≤ m)
    (hl : tail (m+1) < x - totalAt u m) (hh : x - totalAt u m ≤ ordinary (m+1)) :
    ∃ t v w, 2*(m+1) ≤ t ∧ t+4 ≤ 4*(m+1) ∧
      (∀ i ≤ m, v i = u i) ∧ (∀ i < t, w i = v i) ∧ v t = 1 ∧ w t = 4 ∧
      Ready x v t ∧ Ready x w (2*t-4) ∧ count v t ≤ count u m + 1 ∧
      count w (2*t-4) ≤ count u m + 2 ∧ Plain (replaceLast v t) w t (2*t-4) := by
  have hr := standard_ready h (by omega) hl hh
  have he : standard u m (2*(m+1)) = 1 := by unfold standard; split_ifs <;> first | omega | rfl
  obtain ⟨h1,h2⟩ := standard_room (by omega) hl hh
  obtain ⟨t,v,w,ht,ht',hv,hv1,hv2,hw,hw2⟩ := backup (by omega) he h1 h2
  obtain ⟨hrv,hcv⟩ := plain_ready hr hv ht hv2
  have hel := standard_last hr hm ht hv hv1 hv2
  obtain ⟨hrw,hcw⟩ := switched hel hw (by omega) (by omega) hw2
  have hc := stdCost u m (2*(m+1))
  refine ⟨t,v,w,ht,by omega,fun i hi => (hv.1 i (by omega)).trans (keep u m i hi),
    ?_,hv1,?_,hrv,hrw,by omega,by omega,hw⟩
  · intro i hi
    rw [hw.1 _ hi.le]; simp [replaceLast,hi.ne]
  · rw [hw.1 _ le_rfl]; simp [replaceLast]

end MersenneShifts.Stages
