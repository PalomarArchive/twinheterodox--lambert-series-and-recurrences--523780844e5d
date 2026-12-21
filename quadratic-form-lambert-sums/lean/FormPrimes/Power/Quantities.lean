module

public import FormPrimes.Power.Expansion
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace PowerClasses
open Filter Finset Real
open scoped Classical

def window (Z : ℝ) : Finset ℕ :=
  (range (⌊2 * Z⌋₊ + 1)).filter fun p => p.Prime ∧ Z ≤ p

def changes (a : ℕ → ℤ) (r p : ℕ) (Y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Y⌋₊).filter fun n => a (p^r*n) ≠ a n

def few (a : ℕ → ℤ) (r : ℕ) (Z Y u : ℝ) :=
  (window Z).filter fun p => ((changes a r p Y).card : ℝ) ≤ u

def PolynomialSearch (a : ℕ → ℤ) (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ᶠ Z : ℝ in atTop, ((few a r Z (Z ^ C) (Z ^ δ)).card : ℝ) < ε * Z / log Z

def Bounded (a : ℕ → ℤ) := ∃ M : ℕ, ∀ n, |a n| ≤ M

def RationalValue (b : ℕ) (a : ℕ → ℤ) := ∃ q : ℚ, value b a = q

def searchFor (b r : ℕ) :=
  ∀ a : ℕ → ℤ, Bounded a → {n | a n ≠ 0}.Infinite → RationalValue b a →
    PolynomialSearch a r

variable {Z : ℝ} {p n : ℕ}

theorem inWindow (h : p ∈ window Z) : p.Prime ∧ Z ≤ p ∧ (p:ℝ) ≤ 2 * Z := by
  obtain ⟨hm,hp,hz⟩ := mem_filter.mp h
  have hl : p ≤ ⌊2 * Z⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hm)
  exact ⟨hp,hz,(Nat.le_floor_iff' hp.ne_zero).mp hl⟩

private theorem interval (n : ℕ) :
    (2*n).primeCounting ≤ n.primeCounting + (window n).card := by
  simp only [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  obtain ⟨hm,h⟩ := mem_filter.mp hp
  by_cases hn : p ≤ n
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by
    rw [show 2 * (n:ℝ) = ↑(2*n:ℕ) by push_cast; rfl,Nat.floor_natCast];exact mem_range.mp hm : p < ⌊2 * (n:ℝ)⌋₊+1),h,by exact_mod_cast le_of_not_ge hn⟩)

private theorem slope (hn : 4 ≤ n) :
    log 2 / 2 * (n:ℝ) / log n + log 2 / 8 * n / log n ≤
      log 2 / 2 * (↑(2 * n : ℕ):ℝ) / log ↑(2*n:ℕ) := by
  have ht : (4:ℝ) ≤ n := by exact_mod_cast hn
  have ht' : 0 < log (n:ℝ) := log_pos (by linarith)
  have he : 0 < log 2 := log_pos (by norm_num)
  have hl : 2*log 2 ≤ log n := by
    rw [two_mul,← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    exact log_le_log (by norm_num) (by linarith)
  push_cast
  rw [log_mul (by norm_num) (by positivity)]
  field_simp
  nlinarith

theorem log_wins {ε a : ℝ} (he : 0 < ε) (ha : 0 < a) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * log x < ε * x ^ a := by
  filter_upwards [(isLittleO_log_rpow_atTop ha).bound
      (show 0 < ε/(|C|+1) by positivity),eventually_gt_atTop 1] with x hx hx'
  have hl := log_pos hx'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl,abs_of_pos (by positivity : 0 < x^a),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hx
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hl.le]

theorem many_primes :
    ∃ᶠ Z : ℝ in atTop, log 2 / 8 * Z / log Z ≤ ((window Z).card:ℝ) := by
  by_contra hn
  rw [not_frequently,eventually_atTop] at hn
  obtain ⟨z,hz⟩ := hn
  let N := ⌈z⌉₊ + 4
  have hN : 4 ≤ N := by unfold N; omega
  have hzN : z ≤ N := (Nat.le_ceil z).trans (by simp [N])
  have h (k : ℕ) : let n := 2^k*N
                   4 ≤ n ∧ N ≤ n ∧
                    (n.primeCounting:ℝ) ≤ N.primeCounting + log 2 / 2 * n / log n := by
    induction k with
    | zero =>
      simp only [pow_zero,one_mul]
      have := log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
      have := log_pos (by norm_num : (1:ℝ) < 2)
      exact ⟨hN,le_rfl,le_add_of_nonneg_right (by positivity)⟩
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      let n := 2^k*N
      obtain ⟨ht,hu,hi⟩ := ih
      have hw := lt_of_not_ge (hz n (hzN.trans (Nat.cast_le.mpr hu)))
      have he : ((2*n).primeCounting:ℝ) ≤ n.primeCounting + ((window n).card:ℝ) :=
        by exact_mod_cast interval n
      exact ⟨by omega,by omega,he.trans (by linarith [slope ht])⟩
  have ht : Tendsto (fun k : ℕ => ((2^k*N:ℕ):ℝ)) atTop atTop := by
    simpa using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
      (show (0:ℝ) < N by positivity)
  have he : 0 < log 2 / 2 := by exact (by have := log_pos (by norm_num : (1:ℝ) < 2); positivity)
  obtain ⟨k,hk⟩ := (ht.eventually (log_wins he one_pos (N.primeCounting:ℝ))).exists
  have ht' : (1:ℝ) < ↑(2^k*N:ℕ) := by exact_mod_cast (show 1 < 2^k*N by have := (h k).1;omega)
  rw [Real.rpow_one,← lt_div_iff₀ (log_pos ht')] at hk
  have hh := Chebyshev.pi_ge_of_four_le (h k).1
  exact (not_lt_of_ge hh) (lt_of_le_of_lt (h k).2.2 ((add_lt_add_left hk _).trans_eq (by ring)))

end PowerClasses
