module
public import MersenneShifts.Codes
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {x : ℝ} {A : Word} {L J M C W i j n : ℕ}

structure Scale (j L C M : ℕ) : Prop where
  coeff : 256 ≤ C
  big : M = 2^(10*C)
  small : M^(100*C) ≤ j
  size : L = C*j
  bound : Enough L C M

theorem scale (hc : 256 ≤ C) (hl : 2^(4096*C*C) ≤ j) (hu : j ≤ 2^(20000*C*C)) :
    Scale j (C*j) C (2^(10*C)) := by
  have hc' : C ≤ 2^C := Nat.lt_two_pow_self.le
  refine ⟨hc,rfl,?_,rfl,?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by nlinarith : 10*C*(100*C) ≤ 4096*C*C)).trans hl
  have hck : 20000*C*C+3*C+4 ≤ 2^(10*C) := by
    have h1 := Nat.mul_le_mul hc' hc'
    rw [← pow_add] at h1
    have h2 : 20000*C*C+3*C+4 ≤ 2^15 * (C*C) := by norm_num; nlinarith
    apply (h2.trans (Nat.mul_le_mul_left _ h1)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl' : C*j+1 ≤ 2^(C+20000*C*C+1) := by
    have h := Nat.mul_le_mul hc' hu
    rw [← pow_add] at h
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^(C+20000*C*C) := by positivity
    omega
  have hm : 4+2*(C*j+1)*4^C ≤ (2:ℕ)^(2^(10*C)) := by
    have h := Nat.mul_le_mul_right (4^C) (Nat.mul_le_mul_left 2 hl')
    rw [← pow_succ',show (4:ℕ)^C = 2^(2*C) by rw [pow_mul]; rfl,← pow_add] at h
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hck)
    rw [show 20000*C*C+3*C+4 = (C+20000*C*C+1+1+2*C)+2 by omega,pow_add _ _ 2]
    have hpos := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ C+20000*C*C+1+1+2*C)
    rw [show (4:ℕ)^C = 2^(2*C) by rw [pow_mul]; rfl]
    omega
  unfold Enough
  exact_mod_cast hm

theorem Scale.basic (h : Scale j L C M) : 256 ≤ C ∧ 1000*C ≤ M ∧ M^10 ≤ j ∧ 0 < M := by
  have hc := h.coeff
  have hp : 0 < M := by rw [h.big]; positivity
  refine ⟨hc,?_,(Nat.pow_le_pow_right hp (by omega : 10 ≤ 100*C)).trans h.small,hp⟩
  rw [h.big]
  have h1 := Nat.mul_le_mul (by decide : 1000 ≤ (2:ℕ)^10) ((Nat.lt_two_pow_self (n:=C)).le)
  rw [← pow_add] at h1
  exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Scale.bin (h : Scale j L C M) (hi : j ≤ i) (hi' : 2*i ≤ L) :
    ∃ q < 200*C*C, let W := j/(100*C)
                      let J := j+W*q
                      Window J W L C M ∧ J ≤ i ∧ i ≤ J+W := by
  obtain ⟨hc,hm,hj,hp⟩ := h.basic
  have h1 : 100*C*(M+1) ≤ j := by
    have := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 10)).trans hj
    nlinarith
  let W := j/(100*C)
  have hw : M+1 ≤ W := (Nat.le_div_iff_mul_le (by omega : 0 < 100*C)).mpr ((mul_comm _ _).trans_le h1)
  have h2 : 100*C*W ≤ j := Nat.mul_div_le _ _
  have h3 : j < 200*C*W := by
    have : j < 100*C*(W+1) := Nat.lt_mul_div_succ j (by omega)
    nlinarith
  let q := (i-j)/W
  have hq : W*q ≤ i-j := Nat.mul_div_le _ _
  have hq' : i-j < W*(q+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [mul_add,mul_one] at hq'
  have hl := h.size
  unfold W at hq hq' h2
  refine ⟨q,?_,⟨h.bound,hp,hw,by omega,?_,by omega,
    hl.trans_le (Nat.mul_le_mul_left C (Nat.le_add_right _ _))⟩,by omega,by omega⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=W)
    have := (Nat.mul_lt_mul_of_pos_left h3 (by omega : 0 < C))
    rw [show W*(200*C*C) = C*(200*C*W) by ring]
    unfold W at *
    omega
  · rw [mul_assoc] at h2; omega

theorem Scale.price (h : Scale j L C M) : 200*C*C*(labels C).card ≤ M := by
  simp only [labels,card_product,card_range,card_powerset]
  rw [h.big]
  have := h.coeff
  have hc := (Nat.lt_two_pow_self (n:=C)).le
  have he : 2*C+1 ≤ 2^(C+2) := by rw [pow_add]; omega
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 200 ≤ (2:ℕ)^8) hc) hc
  have h2 := Nat.mul_le_mul_left (2:ℕ) (Nat.mul_le_mul_right (2^(2*C+1)) he)
  have h3 := Nat.mul_le_mul h1 h2
  rw [← pow_add,← pow_add,← pow_add,← pow_succ',← pow_add] at h3
  exact h3.trans (Nat.pow_le_pow_right (by decide) (by omega))

end MersenneShifts.Stages.Binary
