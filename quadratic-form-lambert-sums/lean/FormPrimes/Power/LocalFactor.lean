module

public import FormPrimes.Power.Series

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular

open DirichletCharacter Real
abbrev Rules := ∀ p : ℕ, Finset (ZMod p)
def hit (A : Rules) (p : ℕ) (n : ℕ) := mark ((n:ZMod p) ∈ A p)
def rate (A : Rules) (p : ℕ) := ((A p).card:ℝ)/p.totient
def allow (A : Rules) (S : Finset ℕ) (n : ℕ) := mark (∀ p ∈ S, (n:ZMod p) ∉ A p)
def vol (A : Rules) (S : Finset ℕ) := ∏ p ∈ S, (1-rate A p)
def bulk (A : Rules) (S : Finset ℕ) := ∏ p ∈ S, (1+2*rate A p)
def mass (A : Rules) (S : Finset ℕ) := ∑ p ∈ S, rate A p

def Fit (A : Rules) (S : Finset ℕ) :=
  ∀ p ∈ S, Nat.Prime p ∧ (∀ a ∈ A p, IsUnit a) ∧ rate A p * √p ≤ 1/2

variable {S T : Finset ℕ} {p : ℕ} {A : Rules}

theorem rate_nn (A : Rules) (p : ℕ) : 0 ≤ rate A p := by unfold rate; positivity

theorem Fit.primes (h : Fit A S) : ∀ p ∈ S, Nat.Prime p := fun _ hp => (h _ hp).1

theorem Fit.sub (h : Fit A S) (hs : T ⊆ S) : Fit A T := fun p hp => h p (hs hp)

theorem Fit.rate_le (h : Fit A S) (hp : p ∈ S) : rate A p ≤ 1/2 := by
  have ht : (1:ℝ) ≤ √p := Real.one_le_sqrt.mpr (by exact_mod_cast (h.primes _ hp).one_le)
  exact (le_mul_of_one_le_right (rate_nn _ _) ht).trans (h p hp).2.2

theorem Fit.vol_pos (h : Fit A S) : 0 < vol A S := prod_pos fun p hp => by
  linarith [h.rate_le hp]

theorem Fit.vol_le (h : Fit A S) : vol A S ≤ 1 :=
  prod_le_one₀ (fun p hp => by linarith [h.rate_le hp]) fun p _ => sub_le_self _ (rate_nn _ _)

theorem one_bulk (A : Rules) (S : Finset ℕ) : 1 ≤ bulk A S :=
  one_le_prod₀ fun p _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (rate_nn _ _))

structure LocalFactor (A : Rules) (p : ℕ) where
  L : Frame {p}
  c : L.I → ℂ
  eval : L.Shows (hit A p) c p
  mean : c L.main = rate A p
  small : ∀ i, ‖c i‖ ≤ 1/2

theorem at_reduce [NeZero p] (χ : DC p) {n : ℕ} (h : n.Coprime p) :
    (Tone.reduce χ).atNat n = χ n := by
  have he := Tone.apply_extend (Tone.reduce χ).χ (conductor_dvd_level χ) h
  change (Tone.reduce χ).lift (conductor_dvd_level χ) n = _ at he
  rw [Tone.recover] at he; exact he.symm

theorem local_factor (h : Fit A S) (hp : p ∈ S) : Nonempty (LocalFactor A p) := by
  obtain ⟨ht,hu,hs⟩ := h p hp
  have : NeZero p := ⟨ht.ne_zero⟩
  have hφ : (0:ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr ht.pos
  have hφ' : (p.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr ht.pos).ne'
  let v (χ : DC p) := (∑ a ∈ A p, χ a⁻¹) / (p.totient:ℂ)
  let c (χ : DC p) := v χ * (Real.sqrt ((Tone.reduce χ).level:ℝ):ℂ)
  have hl (χ : DC p) : ((Tone.reduce χ).level:ℝ) ≤ p := by
    exact_mod_cast Nat.le_of_dvd ht.pos (conductor_dvd_level χ)
  refine ⟨⟨Frame.single p,c,⟨?_,fun χ _ => hl χ⟩,?_,?_⟩⟩
  · intro n hn
    simp only [packet,prod_singleton] at hn
    change _ = ∑ χ : DC p, c χ * Frame.kernel (Tone.reduce χ) n
    have he (χ : DC p) : c χ * Frame.kernel (Tone.reduce χ) n =
        (∑ a ∈ A p, χ a⁻¹ * χ n) / (p.totient:ℂ) := by
      have hx : (0:ℝ) < (Tone.reduce χ).level := by exact_mod_cast (Tone.reduce χ).pos
      have hw : (Real.sqrt ((Tone.reduce χ).level:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hx).ne'
      rw [Frame.kernel,at_reduce χ hn,← sum_mul]
      unfold c v
      field_simp
    simp_rw [he]
    rw [← sum_div,sum_comm]
    have hh (a : ZMod p) (ha : a ∈ A p) := sum_char_inv_mul_char_eq ℂ (hu _ ha) (n:ZMod p)
    rw [sum_congr rfl hh]
    by_cases hh' : (n:ZMod p) ∈ A p <;> simp [hit,hh',hφ']
  · change c 1 = _
    have he (a : ZMod p) (ha : a ∈ A p) : (1 : DC p) a⁻¹ = 1 :=
      MulChar.one_apply ⟨⟨a⁻¹,a,ZMod.inv_mul_of_unit a (hu a ha),ZMod.mul_inv_of_unit a (hu a ha)⟩,rfl⟩
    rw [show c 1 = v 1 * (Real.sqrt ((Tone.reduce (1:DC p)).level:ℝ):ℂ) from rfl,
      show (Tone.reduce (1:DC p)).level = 1 from (Frame.single p).principal]
    simp [v,sum_congr rfl he,rate]
  · intro χ
    have hv : ‖v χ‖ ≤ rate A p := by
      unfold v; rw [norm_div,Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ hφ.le
      exact (norm_sum_le ..).trans ((sum_le_sum fun a _ => norm_le_one χ a⁻¹).trans_eq (by simp))
    unfold c; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hv (sqrt_le_sqrt (hl χ)) (by positivity) (rate_nn _ _)).trans hs

end Modular

end PowerClasses
