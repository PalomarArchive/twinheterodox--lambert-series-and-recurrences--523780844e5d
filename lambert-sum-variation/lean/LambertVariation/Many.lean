module

public import LambertVariation.Diagonal
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

variable {D S T : Finset ℕ} {t : ℝ} {P M : ℕ}

theorem merten (h : Closed D) (hs : Fit plain S)
    (hf : ∀ d ∈ D, d.primeFactors ⊆ S) :
    vol plain S*Sieve.harmonic D ≤ 1 := by
  induction S using Finset.induction_on generalizing D with
  | empty =>
    have he := h.harmonic_le hs.primes hf
    simpa [vol,Sieve.harmonic] using he
  | @insert p S hp ih =>
    let E := D.filter fun d => ¬ p ∣ d
    have he : Closed E := by
      refine ⟨fun _ hd => h.pos _ (mem_filter.mp hd).1,?_⟩
      intro d hd c hc
      obtain ⟨h1,h2⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨h.div _ h1 _ hc,fun x => h2 (dvd_trans x hc)⟩
    have hg := hs.sub (subset_insert p _)
    have hh := ih he hg (by
      intro d hd r hr
      obtain ⟨h1,h2⟩ := mem_filter.mp hd
      exact (mem_insert.mp (hf d h1 hr)).resolve_left
        (fun x => h2 (x ▸ (Nat.mem_primeFactors.mp hr).2.1)))
    have h₁ : Sieve.harmonic (D.filter fun d => p ∣ d) + Sieve.harmonic E = Sieve.harmonic D :=
      sum_filter_add_sum_filter_not _ _ _
    have h₂ := h.multiples p
    have h₃ : (1-rate plain p)*Sieve.harmonic D ≤ Sieve.harmonic E := by
      rw [plain_rate,density];linarith
    have hv : vol plain (insert p S) = (1-rate plain p)*vol plain S := prod_insert hp
    rw [hv,mul_comm _ (vol ..),mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ hg.vol_pos.le).trans hh

def primes (t : ℝ) := Nat.primesLE ⌊exp t⌋₊

theorem legal (t : ℝ) : Legal plain (primes t) 1 t := by
  have hp (p) (h : p ∈ primes t) : log p ≤ t :=
    (log_le_iff_le_exp (by exact_mod_cast (Nat.prime_of_mem_primesLE h).pos : (0:ℝ) < p)).mpr
      ((show (p:ℝ) ≤ ⌊exp t⌋₊ by exact_mod_cast Nat.le_of_mem_primesLE h).trans (Nat.floor_le
        (exp_pos t).le))
  exact ⟨plain_fit (fun _ h => Nat.prime_of_mem_primesLE h),hp,fun p h => by
    simpa [plain] using hp p h⟩

theorem reciprocal (t : ℝ) : vol plain (primes t)*t ≤ 1 := by
  let N := ⌊exp t⌋₊
  have hf (d : ℕ) (hd : d ∈ Icc 1 N) : d.primeFactors ⊆ primes t := by
    intro p hp
    obtain ⟨ha,hb,hc⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hb).trans
      (mem_Icc.mp hd).2,ha⟩
  have hc : Closed (Icc 1 N) := by
    have he : short N (primes t) = Icc 1 N := filter_true_of_mem hf
    rw [← he]
    exact closed_short ..
  have hh : t ≤ Sieve.harmonic (Icc 1 N) := by
    have he := log_le_harmonic_floor (exp t) (exp_pos _).le
    rw [log_exp,harmonic_eq_sum_Icc] at he
    simpa only [Sieve.harmonic,one_div,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using he
  exact (mul_le_mul_of_nonneg_left hh (legal t).fit.vol_pos.le).trans (merten hc (legal t).fit hf)

def admissible (T : Finset ℕ) (P : ℕ) :=
  (range (3*P)).filter fun n => ∀ p ∈ T, ¬ p ∣ n

theorem admissible_le (ht : 1 ≤ t) (h : Legal plain T 1 t) (hp : exp (5000*t) ≤ (P:ℝ)) :
    ((admissible T P).card:ℝ) ≤ 7*P*vol plain T := by
  have he : ((admissible T P).card:ℝ) = test (3*P) 1 0 (allow plain T) := by
    rw [admissible,← count_mark]
    refine sum_congr rfl fun n _ => ?_
    rw [mark_yes (Nat.modEq_one ..),one_mul]
    simp only [allow,plain,mem_singleton,Nat.dvd_iff_mod_eq_zero]
  have hs := h.upper ht (3*P) 1 0 1 (by decide) (fun _ _ => Nat.coprime_one_left _) (by decide)
  norm_num [penalty] at hs
  have hn : exp (4096*t) ≤ (P:ℝ)*vol plain T := by
    refine le_trans ?_ (mul_le_mul hp (stratified h ht).1 (by positivity) (by positivity))
    rw [← exp_add,exp_le_exp]
    have : √t ≤ t := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    linarith
  rw [he]
  linarith

def reservoir (P : ℕ) (V : ℝ) := (Nat.primesLE P).filter fun p : ℕ => V < p

theorem reservoir_le {V : ℝ} (hv : 0 ≤ V) (P : ℕ) :
    (Nat.primeCounting P:ℝ) ≤ (reservoir P V).card + V := by
  let D := (Nat.primesLE P).filter fun p : ℕ => ¬V < p
  have h : D ⊆ Icc 1 ⌊V⌋₊ := fun p hp => mem_Icc.mpr
    ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le,
      Nat.le_floor (le_of_not_gt (mem_filter.mp hp).2)⟩
  have he : (D.card:ℝ) ≤ V := by
    have hc := card_le_card h
    rw [Nat.card_Icc] at hc
    exact (show (D.card:ℝ) ≤ ⌊V⌋₊ by exact_mod_cast (by omega : D.card ≤ ⌊V⌋₊)).trans
      (Nat.floor_le hv)
  have hd : (reservoir P V).card + D.card = Nat.primeCounting P :=
    (card_filter_add_card_filter_not ..).trans (Nat.primesLE_card_eq_primeCounting P)
  rw [← hd,Nat.cast_add]
  exact add_le_add le_rfl he

theorem reservoir_many {V l : ℝ} (hp : 4 ≤ P) (hl : log P ≤ l) (hv : 0 ≤ V)
    (hu : 4*V*l ≤ P) : (P:ℝ) ≤ 4*(reservoir P V).card*l := by
  have hp' : 0 < log (P:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < P))
  have hh := (div_le_iff₀ hp').mp (Chebyshev.pi_ge_of_four_le hp)
  have he := mul_le_mul (reservoir_le hv P) hl hp'.le (by positivity)
  linarith [mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α:=ℝ) P)]

end LambertVariation.Mesh
