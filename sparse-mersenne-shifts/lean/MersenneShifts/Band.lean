module
public import MersenneShifts.Avoid
public import MersenneShifts.Bridge
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {j L M C T p m d : ℕ} {u v : Word} {S V E : Finset ℕ}

def band (M C : ℕ) := radius M (C+2)

theorem Scale.increase (h : Scale j L C M) (r : ℕ) :
    M^10*radius M r = radius M (r+1) ∧ M ≤ radius M r := by
  obtain ⟨_,_,_,hp⟩ := h.basic
  unfold radius
  rw [← pow_add]
  exact ⟨by congr 1; omega,(pow_one M).symm.trans_le (Nat.pow_le_pow_right hp (by omega))⟩

theorem Scale.fits (h : Scale j L C M) : C*band M C < j ∧ band M C < j := by
  have h1 := h.margin (by omega : C+3 ≤ C+5)
  obtain ⟨hc,hm,_,hp⟩ := h.basic
  have h2 : C ≤ M^10 := by
    have hh := Nat.pow_le_pow_right hp (by decide : 1 ≤ 10)
    rw [pow_one] at hh; omega
  have h3 := Nat.mul_le_mul_right (radius M (C+2)) h2
  rw [(h.increase (C+2)).1] at h3
  change C*radius M (C+2) ≤ radius M (C+3) at h3
  have : 0 < radius M (C+3) := by unfold radius; positivity
  unfold band
  have := Nat.le_mul_of_pos_left (radius M (C+2)) (show 0 < C by omega)
  omega

theorem Scale.space (h : Scale j L C M) :
    let w := length M C (radius M C)
    2*C+M+2 + 2*((M^3+2*M)*(w+1)) + w + C*radius M C ≤ band M C := by
  intro w
  obtain ⟨hc,hm,_,hp⟩ := h.basic
  let R := radius M (C+1)
  have hg : w+M+C*radius M C ≤ R := h.grow C
  have hM : M ≤ M^3 := by
    have hh := Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
    rwa [pow_one] at hh
  have h1 := Nat.mul_le_mul (by omega : M^3+2*M ≤ 3*M^3) (by omega : w+1 ≤ R)
  rw [mul_assoc] at h1
  have h2 : R ≤ M^3*R := Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 100*M^3 ≤ M^10 := by
    have hh := Nat.pow_le_pow_right hp (by decide : 1 ≤ 7)
    rw [pow_one] at hh
    exact (Nat.mul_le_mul_right (M^3) (by omega : 100 ≤ M^7)).trans (by rw [← pow_add])
  have h4 : 100*(M^3*R) ≤ band M C := by
    rw [← mul_assoc,band,← (h.increase (C+1)).1]
    exact Nat.mul_le_mul_right _ h3
  omega

/-- A short subinterval beyond the tested columns is disjoint from
all exceptional positions. The trace theorem forces agreement there. -/
theorem Frame.anchor (h : Frame u v S V j L C M T) (he : E.card ≤ 2*M)
    (hp : p ≤ C) (hp' : 2*j ≤ p*j) (hy : p*j+band M C ≤ 2*T) :
    ∃ y, p*j+2*p+M < y ∧ y ≤ p*j+band M C ∧ y ∉ E ∧ diff u v y = 0 := by
  let w := length M C (radius M C)
  let z := p*j+2*p+M
  have hs := h.scale.space
  change 2*C+M+2+2*((M^3+2*M)*(w+1))+w+C*radius M C ≤ band M C at hs
  obtain ⟨a,ha,ha',hav⟩ := clear_window (V ∪ E) (z/2+1) w
  have hcost := Nat.mul_le_mul_right (w+1) ((card_union_le V E).trans (Nat.add_le_add h.price he))
  have hw : 2*a+w ≤ p*j+band M C := by unfold z at *; omega
  have hz : p*j+2*p+M < 2*a := by unfold z at ha; omega
  have hT := h.size
  have hl := h.room
  have heq := h.scale.size
  refine ⟨2*a,hz,by omega,fun e => hav _ le_rfl (by omega) (mem_union.mpr (.inr e)),?_⟩
  by_contra hn
  have hr := h.scale.grow C
  have hlim := h.scale.margin (by omega : C+1 ≤ C+5)
  have he : |diff u v (2*a)| = 1 := by
    have := diff_le u v (2*a)
    have := abs_pos.mpr hn
    omega
  apply h.no_run (h.trace le_rfl) (by omega : j ≤ 2*a) (by omega) _ (by omega) he
  · intro d hd hd'
    exact h.constant (by omega) (by omega : 2*a+w ≤ 5*T)
      (fun y h1 h2 e => hav _ h1 h2 (mem_union.mpr (.inl e))) hd.le hd'
  · rw [Nat.succ_mul C j]; omega

end MersenneShifts.Stages.Binary
