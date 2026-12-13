module

public import PrimeClasses.Scale

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset Filter
open PrimeProducts (polynomial_nat polynomial_small)

theorem window_size (r d : ℕ) (hr : 0 < r) :
    ∀ᶠ g in atTop, 10*(span g+1) ≤ 2^g ∧ 4*g+1 ≤ (scale r g)^32 ∧
      4*(scale r g)^32 ≤ 2^(2+(r*g^3)*32) ∧ 4*g + 2*((2+(r*g^3)*32)*d) ≤ span g := by
  obtain ⟨n,hn⟩ := polynomial_nat 4 30
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (100*(r*d+d+1))] with g hg hg'
  have h₁ := hn g hg
  have h₂ := Nat.le_self_pow (by decide : 4 ≠ 0) g
  have h₃ := Nat.le_self_pow (by decide : 3 ≠ 0) g
  have h₄ : 2^g ≤ scale r g := Nat.pow_le_pow_right (by decide)
    (h₃.trans (Nat.le_mul_of_pos_left _ hr))
  unfold span
  refine ⟨by omega,(by omega : 4*g+1 ≤ scale r g).trans (Nat.le_self_pow (by decide) _),?_,?_⟩
  · unfold scale
    rw [pow_add,pow_mul 2 (r*g^3) 32]
    exact le_rfl
  nlinarith [Nat.mul_le_mul_right (g^3) hg']

def tune (b c d g : ℕ) := b^(4*((g-c)/d))

theorem fit_scale (b c d : ℕ) (hb : 2 ≤ b) (hd : 0 < d) :
    ∀ᶠ g in atTop, span g ≤ tune b c d g ∧
      ∃ e, c ≤ e ∧ e ≤ c+d ∧ (b:ℝ)^(4*g+1) = (b:ℝ)^(4*e+1)*(tune b c d g:ℝ)^d := by
  obtain ⟨m,hm⟩ := polynomial_nat 4 (2*(d+c+d)^4)
  filter_upwards [eventually_ge_atTop (c+(m+1)*d)] with g hg
  let l := (g-c)/d
  have hm' : m+1 ≤ l := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hl : d*l ≤ g-c := Nat.mul_div_le _ _
  have hl' : g-c < d*(l+1) := Nat.lt_mul_div_succ _ hd
  let e := g-d*l
  have he : c ≤ e ∧ e ≤ c+d := by unfold e;rw [Nat.mul_succ] at hl';omega
  have he' : g = e+d*l := by unfold e;omega
  have hu : g ≤ (d+c+d)*l := by nlinarith
  refine ⟨?_,e,he.1,he.2,?_⟩
  · calc
      span g ≤ 2*((d+c+d)*l)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ ≤ 2^l := by rw [mul_pow,← mul_assoc];exact hm l (by omega)
      _ ≤ b^(4*l) := (Nat.pow_le_pow_left hb l).trans (Nat.pow_le_pow_right (by omega) (by omega))
  change _ = _ * ((b^(4*l):ℕ):ℝ)^d
  rw [Nat.cast_pow,← pow_mul,← pow_add]
  congr 1
  nlinarith

theorem tunable {ι : Type} [Fintype ι] (b c d : ℕ) (w : ι → ℕ) :
    ∀ᶠ g in atTop, ∀ i, (tune b c d g)^w i ≤ amount g := by
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_ge_atTop (b*4*w i)] with g hg
  have hl := (Nat.div_le_self (g-c) d).trans (Nat.sub_le g c)
  unfold tune amount
  rw [← pow_mul]
  apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul hg hl]

theorem error (d b c : ℕ) (A : ℝ) (hb : 2 ≤ b) (hA : 0 ≤ A) :
    ∀ᶠ g in atTop, ∀ e T : ℕ, e ≤ c →
      (b:ℝ)^(4*g+1) = (b:ℝ)^(4*e+1) * T →
      A * (12:ℝ)^g * (span g:ℝ)^d < T := by
  obtain ⟨n,hn⟩ := polynomial_small (4*d) (A * (b:ℝ)^(4*c+1) * 2^d) (3/4)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop n] with g hg
  intro e T he ht
  have hh := hn g hg
  have h₁ : (3/4:ℝ)^g = 12^g / 2^(4*g) := by
    rw [pow_mul,← div_pow];norm_num
  rw [h₁,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,pow_mul] at hh
  have h₂ : (2:ℝ)^(4*g) ≤ (b:ℝ)^(4*g+1) :=
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb : (2:ℝ) ≤ b) _).trans
      (pow_le_pow_right₀ (by norm_cast;omega) (by omega))
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (b:ℝ)^(4*e+1))
  rw [← ht]
  have he' := pow_le_pow_right₀ (by norm_cast;omega : (1:ℝ) ≤ b) (by omega : 4*e+1 ≤ 4*c+1)
  refine (mul_le_mul_of_nonneg_right he' (by positivity)).trans_lt (lt_of_lt_of_le ?_ h₂)
  unfold span
  push_cast
  convert hh using 1
  ring

end PrimeClasses
