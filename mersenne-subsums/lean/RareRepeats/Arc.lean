module

public import RareRepeats.ReadCost
public import RareRepeats.Early

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh
variable {f : ℕ → ℕ} {N k m H Y V J : ℕ} {e : Bool} {α : ℝ} {P : Finset ℕ}

def Arc (z a : ℝ) : Prop :=
  ∃ b : ℤ, a/16 - 1/1000 ≤ z - b ∧ z - b ≤ a/16 + 610/1000

theorem impossible {z : ℝ} (h0 : Arc z 0) (h5 : Arc z 5) (h10 : Arc z 10) : False := by
  obtain ⟨a,la,ha⟩ := h0
  obtain ⟨b,lb,hb⟩ := h5
  obtain ⟨c,lc,hc⟩ := h10
  have ab : a = b := by
    have : a < b+1 := by exact_mod_cast (show (a:ℝ) < b+1 by linarith)
    have : b < a+1 := by exact_mod_cast (show (b:ℝ) < a+1 by linarith)
    omega
  have bc : b = c := by
    have : b < c+1 := by exact_mod_cast (show (b:ℝ) < c+1 by linarith)
    have : c < b+1 := by exact_mod_cast (show (c:ℝ) < b+1 by linarith)
    omega
  subst a b
  linarith

theorem Setup.arc (u : Setup N H Y V P) (s : Pick H P Y V J)
    (h : Failed N k m e α f) (hm : m < Y) (hs : Dim H) (hj : H ≤ J)
    (hJ : 20000 ≤ J) (hu : m ≤ 10*J) (hd : Y+J ≤ 2*m) :
    Arc (2^Y * (R N + α)) (signal P Y f) := by
  have hk : k ≤ Y := by
    have := h.past
    have := h.window
    unfold start Window at *
    omega
  have ht : 2 * (m:ℝ) * q J ≤ 1/1000 := by
    rw [qi,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show 2*m*1000 ≤ 2^J from le_trans (by
      nlinarith [Nat.mul_le_mul_left J hJ]) (Early.squared J (by omega)))
  have hq : (2:ℝ)^Y * q (2*m) ≤ q J := by
    refine (mul_le_mul_of_nonneg_left (qm hd) (by positivity : 0 ≤ (2:ℝ)^Y)).trans ?_
    rw [qi,qi,pow_add]
    exact le_of_eq (by field_simp)
  have hQ : 2*q J ≤ 1/1000 := by
    have : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [qp J]
  obtain ⟨t,t'⟩ := range_resid m (Y+J) (by decide : 0 < 1) h.cap
  obtain ⟨l,r⟩ := u.read_cost s h hm hs hj
  have ht' := mul_le_mul_of_nonneg_left t' (qp J).le
  have h0 := mul_nonneg (qp J).le t
  have h1 := mul_le_mul_of_nonneg_left h.lower (show 0 ≤ (2:ℝ)^Y by positivity)
  have h2 := mul_lt_mul_of_pos_left h.upper (show 0 < (2:ℝ)^Y by positivity)
  unfold bright at l r
  exact ⟨whole f m k e Y,by linarith [h.read hk J],by linarith [h.read hk J]⟩

end Trial
end RareRepeats
