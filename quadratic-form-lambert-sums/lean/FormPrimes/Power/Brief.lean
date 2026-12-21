module

public import FormPrimes.Power.FixedDepth

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Data
open Real Filter
variable {a : ℕ → ℤ} {b r : ℕ} {d : Data a b r} {J : ℕ} {B δ ε Z : ℝ}

def brief (J : ℕ) (ε B δ Z : ℝ) : Plan := ⟨J,1,J^12,Z,log Z/2,B,ε*Z/log Z,pace δ Z⟩

def depthAt (J : ℕ) := (J^12*(4*J))^2

theorem short_test (hJ : 40 ≤ J) (hz : 1 < Z) :
    4*(↑(spanLength J 1):ℝ)*log Z ≤ (↑(J^12:ℕ):ℝ)^2*(log Z/2) := by
  have hj : 0 < J := by omega
  have hh : 8 * spanLength J 1 ≤ (J^12)^2 := by
    have hu := Nat.one_le_pow 8 J hj
    have hk := Nat.le_self_pow (by decide : 12 ≠ 0) J
    unfold spanLength
    calc
      _ ≤ 8*(J^4*(5*J^8)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 40*J^12 := by ring
      _ ≤ _ := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  have hh' : 8*(↑(spanLength J 1):ℝ) ≤ (↑(J^12:ℕ):ℝ)^2 := by exact_mod_cast hh
  linarith [mul_le_mul_of_nonneg_right hh' (log_pos hz).le]

theorem short_ratio (he : 0 < ε) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ Z : ℝ in atTop, Z ≤ (yard Z n)^2*(ε*Z/log Z) := by
  filter_upwards [slow (searchRate_pos hn) 1,(yard_big hn).eventually
    (eventually_ge_atTop (1/ε)),eventually_gt_atTop (1:ℝ)] with Z h hg hz
  rw [pow_one,pace_yard] at h
  have hh : 1 ≤ yard Z n*ε := (div_le_iff₀ he).mp hg
  have hl := log_pos hz
  have hx := hl.trans_le h
  rw [← mul_div_assoc,le_div_iff₀ hl]
  exact (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ Z)).trans (by
    linarith [mul_le_mul_of_nonneg_left hh (mul_nonneg (by linarith) hx.le :
      0 ≤ Z * yard Z n)])

theorem fixed_start (u : d.Ready J) (hB : 1 ≤ B) (hc : (8*B)^2 ≤ (J:ℝ)^12)
    (hf : (J:ℝ)^12 ≤ room J) (he : 0 < ε) (δ : ℝ) :
    ∀ᶠ Z in atTop, (brief J ε B δ Z).Range d (yard Z (r*b)) := by
  have hn : 0 < r*b := by have := d.n_large;omega
  have hj : 40 ≤ J := by have := d.n_large;have := u.large;omega
  filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually
    (eventually_ge_atTop 40000),(yard_big hn).eventually (eventually_ge_atTop 8),
    (yard_big hn).eventually (eventually_ge_atTop ((J:ℝ)^20)),ceiling_yard hn,
    short_ratio he hn] with Z hz ht h8 hu hh hr
  refine ⟨u,hz,ht,rfl,h8,hu,hh,?_,hr,?_,le_rfl,le_rfl,short_test (Z:=Z) hj (by linarith),
    ?_,hB,?_⟩
  · change (↑(1:ℕ):ℝ) ≤ _;rw [Nat.cast_one];linarith
  · change 1 ≤ log Z/2;linarith
  · change (8*B)^2 ≤ (↑(J^12:ℕ):ℝ);rwa [Nat.cast_pow]
  · change (↑(J^12:ℕ):ℝ) ≤ _;rwa [Nat.cast_pow]
end Modular.Data
end PowerClasses
