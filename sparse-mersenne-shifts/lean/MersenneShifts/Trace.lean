module
public import MersenneShifts.Frame
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {j L M C T r m R : ℕ} {u v : Word} {S V : Finset ℕ}

def radius (M r : ℕ) := M^(10*(r+1))
def span (M C R : ℕ) := 2*(M+3)+C*R
def length (M C R : ℕ) := M^3*(span M C R+1)+M+4

theorem Scale.margin (h : Scale j L C M) (hr : r ≤ C+5) : 100*radius M r ≤ j := by
  obtain ⟨hc,hm,_,hp⟩ := h.basic
  apply le_trans (Nat.mul_le_mul_right _ (by omega : 100 ≤ M))
  rw [radius,← pow_succ']
  exact (Nat.pow_le_pow_right hp (by omega : 10*(r+1)+1 ≤ 100*C)).trans h.small

theorem Scale.grow (h : Scale j L C M) (r : ℕ) :
    length M C (radius M r) + M + C*radius M r ≤ radius M (r+1) := by
  obtain ⟨hc,hm,_,hp⟩ := h.basic
  have hm' : 100 ≤ M := by omega
  have hr : M ≤ radius M r := by
    exact (pow_one M).symm.trans_le (Nat.pow_le_pow_right hp (by omega : 1 ≤ 10*(r+1)))
  have hh : span M C (radius M r)+1 ≤ M*radius M r := by
    unfold span
    nlinarith
  have hg : M*radius M r ≤ M^3*(M*radius M r) := Nat.le_mul_of_pos_left _ (by positivity)
  have hc' : 2*M+4+C*radius M r ≤ M*radius M r := by nlinarith
  calc
    _ ≤ 2*(M^3*(M*radius M r)) := by
      unfold length
      have := Nat.mul_le_mul_left (M^3) hh
      omega
    _ = 2*(M^4)*radius M r := by ring
    _ ≤ (M^6*M^4)*radius M r := by
      have h6 := (Nat.pow_le_pow_right hp (by decide : 1 ≤ 6))
      rw [pow_one] at h6
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by unfold radius; rw [← pow_add,← pow_add]; congr 1; omega

/-- At a clean doubled interval the nonzero run would force a periodic
carry. Multipliers of at least three come from earlier induction levels. -/
theorem Frame.no_run (h : Frame u v S V j L C M T) (ht : Trace u v S j T r R)
    (hm : j ≤ m) (hm' : m ≤ 2*T) (hr : 4*m ≤ (r+1)*j)
    (hw : 100*(length M C R + M + C*R) ≤ j)
    {e : ℤ} (he : |e| = 1)
    (hg : ∀ d, m < d → d ≤ m+length M C R → diff u v d = e) : False := by
  have hj := h.size
  have hl := h.room
  have hpos : 0 < j := by unfold length at hw; omega
  obtain ⟨a,ha,ha',hav⟩ := clear_window V m (span M C R)
  have hcost := Nat.mul_le_mul_right (span M C R+1) h.price
  have hb : a+M+3 ≤ m+length M C R := by unfold length; omega
  unfold span at hav
  rw [Nat.succ_mul r] at hr
  apply alternating (hm.trans ha) (by omega : 0 < a) (by omega : 2*(a+M+3) ≤ L) he
    (diff_le u v (2*a)) _ _ (h.bound _ (by omega) (by omega))
  · intro d hd hd'
    refine ⟨hg d (by omega) (by omega),h.changes d (by omega) (by omega) ?_⟩
    intro hds
    exact hav (2*d) (by omega) (by omega) (h.forbid _ hds 2 (by decide) (by omega))
  · intro y hy hy'
    refine ⟨h.constant (by omega) (by omega : 2*(a+M+3) ≤ 5*T)
      (fun i h1 h2 => hav i h1 (by omega)) hy.le hy',?_⟩
    intro i hi k hk hyi
    by_contra heq
    have h3 : 3*i ≤ y := (Nat.mul_le_mul_right i hk).trans hyi.ge
    obtain ⟨d,hd,p,hp,h1,h2⟩ := h.lift ht hi (by omega) (by omega) heq hyi (by omega) (by omega)
    exact hav (p*d) (by omega) (by omega) (h.forbid d hd p (by omega) (by omega))

theorem Frame.trace (h : Frame u v S V j L C M T) (hr : r ≤ C) :
    Trace u v S j T r (radius M r) := by
  have hj := h.size
  have hl := h.room
  have hpos : 0 < j := by
    obtain ⟨_,_,hh,hp⟩ := h.scale.basic
    exact lt_of_lt_of_le (by positivity) hh
  induction r with
  | zero =>
    intro m hm _ hm'
    rw [zero_mul] at hm'
    omega
  | succ r ih =>
    have ht := ih (by omega)
    have hw := h.scale.margin (hr.trans (Nat.le_add_right C 5))
    have hw' := h.scale.grow r
    intro m hm hm' hr' hne
    by_contra hbad
    have clean : ∀ y, m ≤ y → y ≤ m+length M C (radius M r)+M → Clean u v j 2 y := by
      intro y hy hy' i hi k hk he
      by_contra hne'
      have h2 : 2*i ≤ y := (Nat.mul_le_mul_right i hk).trans he.ge
      have hh : 4*i ≤ r*j := by rw [Nat.succ_mul r] at hr'; omega
      obtain ⟨d,hd,p,hp,h1,h2⟩ := h.lift ht hi (by omega) hh hne' he (by omega) (by omega)
      exact hbad ⟨d,hd,p,by omega,by omega,by omega⟩
    obtain ⟨e,he,hg⟩ := persist (c:=carry u v j L) (b:=m+length M C (radius M r))
      (M:=M) (g:=diff u v) (by omega) (by omega)
      (fun i hi hi' => h.bound i (by omega) (by omega)) (fun i _ _ => diff_le _ _ i)
      (fun i hi hi' => (clean _ hi hi').low (by omega) (by omega)) hne
    exact h.no_run ht hm hm' hr' (by omega) he hg

end MersenneShifts.Stages.Binary
