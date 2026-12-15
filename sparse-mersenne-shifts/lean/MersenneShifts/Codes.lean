module
public import MersenneShifts.Early
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {x : ℝ} {A u v : Word} {L J t s i k M C W p : ℕ}

/-- Common window for a batch of trials. -/
structure Window (J W L C M : ℕ) : Prop where
  carry : Enough L C M
  pos : 1 ≤ M
  width : M+1 ≤ W
  coeff : 2 ≤ C
  narrow : 100*(C*W) ≤ J
  length : 2*J ≤ L
  cap : L ≤ C*J

theorem Window.small (w : Window J W L C M) : 200*W ≤ J ∧ 12 ≤ J ∧ 10*M ≤ J := by
  have := Nat.mul_le_mul_right W w.coeff
  have := w.narrow
  have := w.pos
  have := w.width
  omega

def margin (J p t : ℕ) := 4*t+J ≤ 4*(p*J) ∧ 4*(p*J)+J ≤ 8*t

theorem Window.room (w : Window J W L C M) (hp : p ≤ 2*C) (ht : margin J p t) :
    p*(J+W)+2*M+2*p+2 ≤ (p+1)*(J-M) ∧ p*(J+W)+2*M+2*p ≤ 2*t := by
  have hC := Nat.mul_le_mul_right W hp
  rw [mul_assoc] at hC
  have := w.pos
  have := w.width
  have := w.narrow
  have := w.small
  have := Nat.le_mul_of_pos_right p (show 0 < W by omega)
  have := Nat.mul_le_mul_left p (show M ≤ W by omega)
  rw [Nat.succ_mul p (J-M),Nat.mul_sub_left_distrib,mul_add]
  unfold margin at ht
  omega

def data (u : Word) (J C M : ℕ) : Finset ℕ :=
  (range (2*C+1)).filter fun r => selection u (r*(J-M)+M-1) = 1

def tag (J C t p : ℕ) :=
  (p=1 ∧ 5*t ≤ 8*J) ∨ (p.Prime ∧ p ≤ 2*C ∧ margin J p t)

theorem late (w : Window J W L C M) (h : Trial x A u i t L) (h' : Trial x A v k s L)
    (hi : J ≤ i) (hk : k ≤ J+W) (hik : i+2 ≤ k)
    (ht : 2*t ≤ L) (_hs : 2*s ≤ L) (hp : p.Prime) (hp' : p ≤ 2*C)
    (hm : margin J p t) (hm' : margin J p s) (he : data u J C M = data v J C M) : False := by
  obtain ⟨hroom, h1⟩ := w.room hp' hm
  have h2 := (w.room hp' hm').2
  have := w.small
  apply records hp w.pos (show J = J-M+M by omega) (Nat.le_add_right J W) hroom
    (h1.trans ht) (u:=u) (v:=v) (fun d hd _ => h.rest _ (by omega)) (fun d hd _ => h'.rest _ (by omega))
    _ _ _ hi (by omega) h.switch ((h'.keep _ (by omega)).trans h.old.selected)
    (h.rest _ (by omega)) (h'.single (by omega : 2*J > k+2) (by omega : J ≤ i+1) (by omega))
  · intro r _ hr
    have hmem : r ∈ data u J C M ↔ r ∈ data v J C M := by rw [he]
    simp only [data,mem_filter,mem_range,show r < 2*C+1 by omega,true_and] at hmem
    have := selection_range u (r*(J-M)+M-1)
    have := selection_range v (r*(J-M)+M-1)
    omega
  · intro d _ hd
    exact h.bound h' w.carry (by omega) hi (by omega) (hd.trans (h1.trans (ht.trans w.cap)))
      (hd.trans h1) (hd.trans h2)
  · intro d hd _
    unfold margin at hm hm'
    rw [h.done d (by omega),h'.done d (by omega)]

/-- There are three cases. The switch costs too much, the failure is
early, or a short record identifies the position of the switch. -/
def Label (x : ℝ) (A : Word) (J L C M i : ℕ) (code : ℕ × ℕ × Finset ℕ) :=
  code.1 = i%2 ∧
    ((code.2.1 = 0 ∧ ¬ correction i < x-totalAt A i) ∨
    ∃ t u, Trial x A u i t L ∧ 2*t ≤ L ∧ tag J C t code.2.1 ∧ code.2.2 = data u J C M)

def labels (C : ℕ) := range 2 ×ˢ range (2*C+1) ×ˢ (range (2*C+1)).powerset

def Trials (x : ℝ) (A : Word) (j n L : ℕ) :=
  ∀ i, j < i → i ≤ n → Eligible x A i → correction i < x-totalAt A i →
    ∃ t, 2*t ≤ L ∧ ∃ u, Failed x (replaceLast A i) u i t

variable {j n : ℕ}

theorem encode (w : Window J W L C M) (h : Trials x A j n L)
    (hi : J ≤ i) (hij : j < i) (hin : i ≤ n) (he : Eligible x A i) :
    ∃ code ∈ labels C, Label x A J L C M i code := by
  have := w.coeff
  have := w.small
  by_cases ha : correction i < x-totalAt A i
  · obtain ⟨t,ht,u,hu⟩ := h i hij hin he ha
    obtain ⟨p,hp,hp'⟩ : ∃ p, p ≤ 2*C ∧ tag J C t p := by
      by_cases hs : 5*t ≤ 8*J
      · exact ⟨1,by omega,Or.inl ⟨rfl,hs⟩⟩
      obtain ⟨p,h1,h2,h3⟩ := choose_prime (by omega : 0 < J) (by omega : 8*J < 5*t)
        ((show t ≤ L by omega).trans w.cap)
      exact ⟨p,h2,Or.inr ⟨h1,h2,h3⟩⟩
    refine ⟨(i%2,p,data (trunc u t) J C M),?_,rfl,.inr ⟨t,_,trial_of_failure
      (by omega) he hu (by omega),ht,hp',rfl⟩⟩
    simp only [labels,mem_product,mem_range,mem_powerset]
    exact ⟨by omega,by omega,filter_subset _ _⟩
  exact ⟨(i%2,0,∅),by simp [labels,Nat.mod_lt i (by decide : 0 < 2)],rfl,.inl ⟨rfl,ha⟩⟩

theorem distinct (w : Window J W L C M) (hi : J ≤ i) (hk : k ≤ J+W)
    (hik : i < k) (hel : Eligible x A k) {code : ℕ × ℕ × Finset ℕ}
    (h : Label x A J L C M i code) (h' : Label x A J L C M k code) : False := by
  have := w.small
  obtain ⟨hi',⟨_,hn⟩|⟨t,u,hu,ht,htag,he⟩⟩ := h
  · exact hn (affordable hel (by omega) hik (by omega))
  obtain ⟨hk',⟨h0,_⟩|⟨s,v,hv,hs,htag',he'⟩⟩ := h'
  · rcases htag with ⟨h1,_⟩|⟨hp,_⟩
    · omega
    · have := hp.two_le; omega
  rcases htag with ⟨h1,hh⟩|⟨hp,hp',hm⟩ <;> rcases htag' with ⟨h2,hh'⟩|⟨hq,_,hm'⟩
  · exact early hu hv w.carry (by omega) (by omega) w.coeff w.length hi hik hh hh'
  · have := hq.two_le; omega
  · have := hp.two_le; omega
  · exact late w hu hv hi hk (by omega) ht hs hp hp' hm hm' (he.symm.trans he')

end MersenneShifts.Stages.Binary
