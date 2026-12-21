module

public import FormPrimes.Power.Search

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings
open Real
variable {s : Settings} {d k l : ℕ} {Z : ℝ}

theorem choose_lower (hz : 1 < Z) (hd : 0 < d)
    (hh : 2*k < d) (hs : 2*d*√Z ≤ (l:ℝ)) :
    Z^k < (l.choose d:ℝ) := by
  have hz' := zero_lt_one.trans hz
  have ht : 1 < √Z := by nlinarith [sqrt_nonneg Z,sq_sqrt hz'.le]
  have ht' : (d:ℝ) ≤ d*√Z := le_mul_of_one_le_right (by positivity) ht.le
  have hs' : (d:ℝ) ≤ l := by linarith
  have hl : d ≤ l := by exact_mod_cast hs'
  have hy : √Z*d ≤ (↑(l+1-d:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (d:ℝ)^d)).mp
  calc
    _ < (√Z)^d * (d:ℝ)^d := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      have h := pow_lt_pow_right₀ ht hh
      rwa [pow_mul,sq_sqrt hz'.le] at h
    _ ≤ (↑(l+1-d:ℕ):ℝ)^d := by rw [← mul_pow];gcongr
    _ ≤ ((l.descFactorial d):ℝ) := by exact_mod_cast l.pow_sub_le_descFactorial d
    _ ≤ _ := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_comm]
      gcongr
      exact_mod_cast d.factorial_le_pow

def Saves (s : Settings) (k : ℕ) :=
  ∀ E : Finset ℕ, E.card ≤ s.errors → (∀ e ∈ E, 0 < e) →
  ∀ t : ℕ, 0 < t → ∃ z : ℕ, 0 < z ∧ (z:ℝ) ≤ s.Z^k ∧
    ResidualCover E t (t*z) s.a s.depth

theorem Saves.matchable (h : s.Saves k) (hz : 1 < s.Z)
    (hh : 2*(s.A+k+s.height) < s.d) (hs : 2*s.d*√s.Z ≤ s.floor) : s.Matchable := by
  intro E he hp t ht ht' Q hq hq' l hl
  obtain ⟨z,hz',hu,hc⟩ := h E he hp t ht
  refine ⟨t*z*Q,by positivity,dvd_mul_left ..,?_,hc.lift (dvd_mul_right ..)⟩
  apply Nat.cast_lt (α:=ℝ) |>.mp
  refine lt_of_le_of_lt ?_ (choose_lower hz (by omega) hh (hs.trans hl))
  rw [Nat.cast_mul,Nat.cast_mul,pow_add,pow_add]
  have := zero_lt_one.trans hz
  gcongr

theorem save_all (hz : 1 < s.Z) (ha : 1 ≤ s.a) (h : (s.a:ℝ) ≤ s.Z) :
    s.Saves s.errors := by
  intro E he hp t _
  have hh := reserve_size (t:=t) hp ha
  refine ⟨_,hh.1,(Nat.cast_le.mpr hh.2).trans ?_,reserve_cover⟩
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h _).trans (pow_le_pow_right₀ hz.le he)

theorem save_initial (h : ∃ m : ℕ, s.a ≤ 2^m ∧ (s.depth.factorial:ℝ)^m ≤ s.Z) :
    s.Saves 1 := by
  intro E _ hp t _
  obtain ⟨m,h₁,h₂⟩ := h
  exact ⟨_,pow_pos (Nat.factorial_pos _) m,by rwa [Nat.cast_pow,pow_one],factorial_cover hp h₁⟩

end Modular.Settings

end PowerClasses
