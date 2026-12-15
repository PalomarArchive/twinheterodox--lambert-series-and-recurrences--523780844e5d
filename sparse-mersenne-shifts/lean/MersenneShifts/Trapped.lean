module
public import MersenneShifts.Switch
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

variable {x : ℝ} {u v w : Word} {m n t q H C : ℕ}

def agrees (u v : Word) (m : ℕ) := ∀ i ≤ m, v i = u i

/-- Failure to get as far as H with a given total number of changes. -/
def Trapped (x : ℝ) (u : Word) (m C H : ℕ) : Prop :=
  ∀ v n, Ready x v n → m ≤ n → agrees u v m → count v n ≤ C → n < H

theorem failure_forced (h : Trapped x u m C H) (hr : Ready x v n)
    (hm : m ≤ n) (ha : agrees u v m) (hc : count v n ≤ C) :
    ∃ j w, n ≤ j ∧ Plain v w n j ∧ Ready x w j ∧
    tail (j+1) < x - totalAt w j ∧ x - totalAt w j ≤ ordinary (j+1) := by
  have hn := h v n hr hm ha hc
  rcases attempt ⟨hr.positive,hr.room⟩ hn.le with ⟨w,hp,hx⟩|⟨t,_,w,hf⟩
  · obtain ⟨hw,hh⟩ := plain_ready hr hp hn.le hx
    exact (lt_irrefl H (h w H hw (hm.trans hn.le)
      (fun i hi => (hp.1 i (hi.trans hm)).trans (ha i hi)) (hh.trans_le hc))).elim
  obtain _|j := t
  · have := hf.later; omega
  have hj := Nat.le_of_lt_succ hf.later
  have h1 := hf.lower
  have h2 := hf.upper
  have ht : totalAt w (j+1) = totalAt w j + ordinary (j+1) := by
    rw [step_total,hf.last]; simp [value,ordinary]
  have hp : Plain v w n j := ⟨hf.plain.1,fun i hi h' => hf.plain.2 i hi (by omega)⟩
  have hw : FitsTail x w j := by
    have hh := (tail_bounds (j+1)).1
    have hpos := zp (j+1)
    constructor
    · nlinarith
    · rw [tailStep]
      nlinarith
  exact ⟨j,w,hj,hp,(plain_ready hr hp hj hw).1,by linarith,by linarith⟩

theorem trial (h : Trapped x u m C H) (hel : Eligible x v t)
    (hm : m < t) (ha : agrees u v m) (hc : count v t + 1 ≤ C)
    (hh : t ≤ H) (hp : correction t < x - totalAt v t) :
    ∃ l ≤ 2*H, ∃ w, Failed x (replaceLast v t) w t l := by
  have he := replace_total hel.selected
  have hf : FitsTail x (replaceLast v t) t :=
    ⟨by linarith, by linarith [hel.fits.2,(Restoration.corr_bounds (show 3 ≤ t by have := hel.size; omega)).1]⟩
  rcases attempt hf (by omega : t ≤ 2*H) with ⟨w,hw,hr⟩|hf'
  · obtain ⟨hw',hc'⟩ := switched hel hw (by omega) (by omega) hr
    have he' : agrees u w m := by
      intro i hi
      rw [hw.1 _ (by omega),replaceLast,ite_eq_right (by omega : i ≠ t),ha _ hi]
    have := h _ _ hw' (by omega) he' (hc'.trans hc)
    omega
  · exact hf'

/-- A completed chain contains every ordinary digit following each standard
start through the endpoint of its block. All selected positions have positive
remainder at most the corresponding ordinary tail. -/
structure Chain (x : ℝ) (v : Word) (q n : ℕ) : Prop where
  size : q ≤ n
  ready : Ready x v n
  first : q+1 ≤ n → v (q+1) = 0 ∨ v (q+1) = 1
  room : ∀ i, q < i → i ≤ n → v i = 1 → FitsTail x v i
  full : ∀ a, q < a → a ≤ n → 1 < v a →
    2*a-2 ≤ n ∧ ∀ i, a < i → i ≤ 2*a-2 → v i = 1

theorem Chain.zero (hr : Ready x v q) : Chain x v q q :=
  ⟨le_rfl,hr,by omega,fun _ i j => (i.not_ge j).elim,fun _ i j => (i.not_ge j).elim⟩

theorem Chain.available (h : Chain x v q n) (ht : q+2 ≤ t) (ht' : t ≤ n) (hs : v t = 1)
    (hq : 5 ≤ q) (hb : ∀ a, q < a → a < t → 1 < v a → 2*a ≤ t+2)
    (ha : ∀ a ≤ q, 1 < v a → 2*a ≤ q+4) : Eligible x v t := by
  refine ⟨by omega,hs,h.room t (by omega) ht' hs,
    fun i hi => h.ready.valid i (hi.trans ht'),fun i hi => h.ready.alphabet i (hi.trans ht'),
    fun i j hij hj => h.ready.spaced i j hij (hj.trans ht'),?_⟩
  intro i hi hc
  rcases le_or_gt i q with e|e
  · exact (ha i e hc).trans (by omega)
  exact hb i e hi hc

theorem plain_fits (hp : Plain u v m n) (hx : FitsTail x v n)
    (hl : m ≤ t) (hr : t ≤ n) : FitsTail x v t := by
  refine ⟨(plain_mono hp hl hr).trans_lt hx.1,?_⟩
  suffices totalAt v n + tail n ≤ totalAt v t + tail t by linarith [hx.2]
  clear hx
  induction n,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have h := ih ⟨hp.1,fun i hi hi' => hp.2 i hi (by omega)⟩
    rw [tailStep n] at h
    rw [step_total]
    rcases hp.2 _ (show m < n+1 by omega) le_rfl with e|e
    · rw [e,show value (n+1) 0 = 0 by simp [value]]
      linarith [(ord_bounds (n:=n+1) (by omega)).1,zp (n+1),sq_nonneg (z (n+1))]
    · rw [e,show value (n+1) 1 = ordinary (n+1) by simp [value,ordinary]]
      linarith

theorem Chain.extend (h : Chain x v q n) (hn : n ≤ t)
    (hp : Plain v w n t) (hr : Ready x w t) : Chain x w q t := by
  refine ⟨h.size.trans hn,hr,?_,?_,?_⟩
  · intro ht
    by_cases he : q+1 ≤ n
    · rw [hp.1 _ he]
      exact h.first he
    exact hp.2 _ (by omega) ht
  · intro i hi hi' hs
    rcases le_or_gt n i with h1|h1
    · exact plain_fits hp ⟨hr.positive,hr.room⟩ h1 hi'
    rw [hp.1 i h1.le] at hs
    unfold FitsTail
    rw [agree_total (u:=v) (fun j hj => hp.1 j (hj.trans h1.le))]
    exact h.room _ hi h1.le hs
  · intro a ha ha' hc
    by_cases e : n < a
    · rcases hp.2 a e ha' with h0|h0 <;> linarith
    rw [hp.1 a (by omega)] at hc
    obtain ⟨hl,hf⟩ := h.full a ha (by omega) hc
    exact ⟨hl.trans hn,fun i hi hi' => (hp.1 i (hi'.trans hl)).trans (hf i hi hi')⟩

end MersenneShifts.Stages
