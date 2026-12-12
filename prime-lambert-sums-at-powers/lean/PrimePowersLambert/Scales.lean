module

public import PrimePowersLambert.Progression

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

theorem size_bounds (g t C B s : ℕ) (hg : 0 < g) (ht : t = 2^g)
    (hc : C = 10*(16*g+1)) (hb : B = C^(2*g)) (hs : s = 12^g) :
    C ≤ t^9 ∧ s ≤ t^4 ∧ B ≤ 2^(t^8) := by
  have h₁ : g ≤ t := ht ▸ (Nat.lt_two_pow_self (n := g)).le
  have h₂ : 2 ≤ t := ht ▸ (show 2^1 ≤ 2^g from Nat.pow_le_pow_right (by decide) hg)
  have h₃ : 256 ≤ t^8 := Nat.pow_le_pow_left h₂ 8
  have h₄ : C ≤ t^9 := by rw [pow_succ];nlinarith
  refine ⟨h₄,?_,?_⟩
  · rw [hs,ht,← pow_mul,mul_comm g,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  calc
    B ≤ (t^9)^(2*g) := hb ▸ Nat.pow_le_pow_left h₄ _
    _ = 2^(18*g*g) := by rw [ht,← pow_mul,← pow_mul];congr 1;ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [show 8 = 6+1+1 by decide,pow_succ,pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul
        ((by decide : 18 ≤ 2^6).trans (Nat.pow_le_pow_left h₂ _)) h₁) h₁

theorem first_bound (g D C B s : ℕ) (hg : 0 < g) (hd : D ≤ g)
    (hc : C = 10*(16*g+1)) (hb : B = C^(2*g)) (hs : s = 12^g) :
    D*(16*g+1)*(B^s)^s ≤ 2^((2^g)^20) ∧ B ≤ 2^((2^g)^20) ∧
    C ≤ 2^((2^g)^20) := by
  let t := 2^g
  have ht : 2 ≤ t := Nat.pow_le_pow_right (by decide : 0<2) hg
  obtain ⟨h₁,h₂,h₃⟩ := size_bounds g t C B s hg rfl hc hb hs
  have h₄ := (Nat.lt_two_pow_self (n := g)).le
  have h₅ : B ≤ 2^(t^20) := h₃.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide)))
  have h₆ : C ≤ B := by
    rw [hb];exact Nat.le_self_pow (by omega) _
  refine ⟨?_,h₅,h₆.trans h₅⟩
  have hs' : D ≤ 2^(t^8) := le_trans (by omega : D ≤ C) (h₆.trans h₃)
  have hl : 16*g+1 ≤ 2^(t^8) := le_trans (by omega : 16*g+1 ≤ C) (h₆.trans h₃)
  calc
    _ ≤ 2^(t^8)*2^(t^8)*((2^(t^8))^s)^s :=
      Nat.mul_le_mul (Nat.mul_le_mul hs' hl) (Nat.pow_le_pow_left (Nat.pow_le_pow_left h₃ _) _)
    _ = 2^(t^8*(2+s*s)) := by
      rw [← pow_mul _ s s,← pow_mul 2 (t^8) (s*s),← pow_add,← pow_add];congr 1;ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      change _ ≤ t^20
      rw [show 20 = 8+12 by decide,pow_add]
      apply Nat.mul_le_mul_left
      have hx : s*s ≤ t^8 := by simpa [← pow_add] using Nat.mul_le_mul h₂ h₂
      rw [show 12 = 8+4 by decide,pow_add]
      have ht' : 16 ≤ t^4 := Nat.pow_le_pow_left ht 4
      have hp : 0 < t^8 := by positivity
      nlinarith

theorem second_bound (g F s m : ℕ) (hg : 0 < g) (hf : F = 2^((2^g)^20))
    (hs : s = 12^g) (hm : m = s * (12*g)) :
    F*(F^3)^s*((F^3)^m)^m ≤ 2^(2^(50*g)) := by
  let t := 2^g
  have ht : 2 ≤ t := Nat.pow_le_pow_right (by decide : 0<2) hg
  have hg' : g ≤ t := (Nat.lt_two_pow_self (n := g)).le
  have hs' : s ≤ t^4 := by
    change s ≤ (2^g)^4
    rw [hs,← pow_mul,mul_comm g,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hm' : m ≤ t^9 := by
    rw [hm,show 9 = 4+5 by decide,pow_add]
    apply Nat.mul_le_mul hs'
    rw [pow_succ]
    exact Nat.mul_le_mul ((by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_left ht _)) hg'
  have hm₂ : m*m ≤ t^18 := by simpa [← pow_add] using Nat.mul_le_mul hm' hm'
  have hs₂ := hs'.trans (Nat.pow_le_pow_right (by omega : 0<t) (by decide : 4 ≤ 18))
  have h₁ : 1+3*s+3*m*m ≤ t^30 := by
    rw [show 30 = 18+12 by decide,pow_add]
    have h₂ : 4096 ≤ t^12 := Nat.pow_le_pow_left ht 12
    have h₃ : 0 < t^18 := by positivity
    nlinarith
  calc
    _ = F^(1+3*s+3*m*m) := by rw [pow_add,pow_add,pow_one,pow_mul,pow_mul _ (3*m),pow_mul]
    _ ≤ F^(t^30) := Nat.pow_le_pow_right (by rw [hf];positivity) h₁
    _ = _ := by rw [hf,← pow_mul,← pow_add,← pow_mul,mul_comm g]

end PrimePowersLambert
