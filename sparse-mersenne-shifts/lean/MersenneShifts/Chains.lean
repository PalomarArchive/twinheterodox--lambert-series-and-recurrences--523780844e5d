module
public import MersenneShifts.Trapped
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

variable {x : ℝ} {u v w : Word} {m n t q H C : ℕ}

theorem Chain.block (h : Chain x v q n) (hn : 4 ≤ n)
    (hl : tail (n+1) < x - totalAt v n) (hh : x - totalAt v n ≤ ordinary (n+1)) :
    Chain x (standard v n) q (2*(n+1)) := by
  have hr := standard_ready h.ready hn hl hh
  have hq := h.size
  have h1 (i : ℕ) (hi : n+2 < i) : standard v n i = 1 := by
    unfold standard; split_ifs <;> first | omega | rfl
  refine ⟨by omega,hr,?_,?_,?_⟩
  · intro _
    by_cases he : q+1 ≤ n
    · rw [keep _ _ _ he]; exact h.first he
    left
    unfold standard
    split_ifs <;> first | omega | rfl
  · intro i hi hi' hs
    by_cases he : i ≤ n
    · rw [keep v n _ he] at hs
      unfold FitsTail
      rw [agree_total (u:=v) (n:=i) (fun j hj => keep v n j (hj.trans he))]
      exact h.room _ hi he hs
    have he' : n+2 < i := by
      unfold standard at hs; split_ifs at hs <;> first | omega | norm_num at hs
    have hp := hr.positive
    have hr' := hr.room
    have hplain : Plain (standard v n) (standard v n) i (2*(n+1)) :=
      ⟨fun _ _ => rfl,fun j hj _ => Or.inr (h1 j (by omega))⟩
    exact plain_fits hplain ⟨hp,hr'⟩ le_rfl hi'
  · intro a ha ha' hc
    by_cases he : a ≤ n
    · rw [keep _ _ _ he] at hc
      obtain ⟨hb,hf⟩ := h.full a ha he hc
      exact ⟨by omega,fun i hi hi' => (keep v n i (hi'.trans hb)).trans (hf i hi hi')⟩
    have e : a = n+2 := by
      unfold standard at hc; split_ifs at hc <;> first | omega | linarith
    exact ⟨by omega,fun i hi _ => h1 i (by omega)⟩

theorem extend_once (h : Trapped x u m C H) (hr : Chain x v q n)
    (hm : m ≤ q) (hq : 5 ≤ q) (ha : agrees u v m) (hc : count v n ≤ C) :
    ∃ w t, Chain x w q (2*(t+1)) ∧ n ≤ t ∧ agrees v w n ∧
      count w (2*(t+1)) ≤ count v n+1 ∧ w (t+2) = 4 := by
  have hn := hr.size
  obtain ⟨t,y,ht,hp,hy,hl,hh⟩ := failure_forced h hr.ready (by omega) ha hc
  have he := (plain_ready hr.ready hp ht ⟨hy.positive,hy.room⟩).2
  refine ⟨standard y t,t,(hr.extend ht hp hy).block (by omega) hl hh,ht,
    fun i hi => (keep y t i (hi.trans ht)).trans (hp.1 i hi),?_,?_⟩
  · rw [← he]
    exact stdCost y t _
  · unfold standard; split_ifs <;> first | omega | rfl

theorem repeat_blocks (h : Trapped x u m C H) (hr : Chain x v q n)
    (hm : m ≤ q) (hq : 5 ≤ q) (ha : agrees u v m) (r : ℕ) (hc : count v n + r ≤ C) :
    ∃ w l, Chain x w q l ∧ 2^r*n ≤ l ∧ agrees v w n ∧ count w l ≤ count v n+r := by
  induction r with
  | zero => exact ⟨v,n,hr,by simp,fun _ _ => rfl,by simp⟩
  | succ r ih =>
    obtain ⟨y,l,hy,hl,he,hc'⟩ := ih (by omega)
    have hn := hr.size
    have hnl := (Nat.le_mul_of_pos_left n (show 0 < (2:ℕ)^r by positivity)).trans hl
    obtain ⟨w,t,hw,ht,hw',hcw,_⟩ :=
      extend_once h hy hm hq (fun i hi => (he i (by omega)).trans (ha i hi)) (by omega)
    refine ⟨w,_,hw,?_,fun i hi => (hw' _ (hi.trans hnl)).trans (he i hi),by omega⟩
    rw [pow_succ',mul_assoc]
    omega

structure LongBlock (x : ℝ) (q R : ℕ) (v : Word) (n T : ℕ) : Prop where
  chain : Chain x v q n
  distance : 2^R*q ≤ T
  through : 5*T ≤ n
  selected : ∀ i, T < i → i ≤ 2*T-2 → v i = 1

theorem long_block (h : Trapped x u m C H) (hr : Ready x v q)
    (hm : m ≤ q) (hq : 5 ≤ q) (ha : agrees u v m) (R : ℕ) (hc : count v q + R + 3 ≤ C) :
    ∃ w n T, LongBlock x q R w n T ∧ agrees v w q ∧ count w n ≤ count v q+R+3 := by
  obtain ⟨y,l,hy,hl,he,hyc⟩ := repeat_blocks h (Chain.zero hr) hm hq ha R (by omega)
  have hq' := hy.size
  obtain ⟨z,t,hz,ht,he',hzc,hlast⟩ :=
    extend_once h hy hm hq (fun i hi => (he i (hi.trans hm)).trans (ha i hi)) (by omega)
  have haz : agrees v z q := fun i hi => (he' i (hi.trans hq')).trans (he i hi)
  obtain ⟨w,n,hw,hn,he'',hwc⟩ := repeat_blocks h hz hm hq
    (fun i hi => (haz i (hi.trans hm)).trans (ha i hi)) 2 (by omega)
  norm_num at hn
  refine ⟨w,n,t+2,⟨hw,by omega,by omega,?_⟩,
    fun i hi => (he'' i (by omega)).trans (haz i hi),by omega⟩
  intro i hi hi'
  have := hz.full (t+2) (by omega) (by omega) (by rw [hlast]; norm_num)
  exact (he'' _ (by omega)).trans (this.2 i hi hi')

end MersenneShifts.Stages
