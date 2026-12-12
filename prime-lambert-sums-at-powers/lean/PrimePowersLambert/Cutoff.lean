module

public import PrimePowersLambert.Design
public import PrimePowersLambert.PrimeMass

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

open scoped Classical

def primes (c : ℕ → ℕ → ℤ) (U R : ℕ) : Finset ℕ :=
  (Ioc 0 R).filter (fun p => active c p ∧ ¬ p ∣ U)

theorem primes_iff (c : ℕ → ℕ → ℤ) (U R p : ℕ) :
    p ∈ primes c U R ↔ active c p ∧ ¬p ∣ U ∧ p ≤ R := by
  simp only [primes,mem_filter,mem_Ioc]
  exact ⟨fun ⟨⟨_,h⟩,a,b⟩ => ⟨a,b,h⟩,fun ⟨a,b,h⟩ => ⟨⟨a.1.pos,h⟩,a,b⟩⟩

theorem primes_card (c : ℕ → ℕ → ℤ) (U R : ℕ) : (primes c U R).card ≤ R := by
  simpa using card_le_card (show primes c U R ⊆ Ioc 0 R from filter_subset ..)

theorem unbounded (c : ℕ → ℕ → ℤ) (hc : ¬Summable (cost c)) (U : ℕ) (hu : 0 < U)
    (B : ℝ) : ∃ R, B < ∑ p ∈ primes c U R, (1:ℝ)/p := by
  by_contra! h
  apply hc
  apply summable_of_sum_le (c := (∑ p ∈ range (U+1), cost c p)+B)
  · intro p;unfold cost;split <;> positivity
  intro S
  obtain ⟨R,hR⟩ := S.finite_toSet.bddAbove
  rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ U)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
    intro p _ _;unfold cost;split <;> positivity
  simp only [cost,← sum_filter]
  apply le_trans _ (h R)
  apply sum_le_sum_of_subset_of_nonneg _ (by intros;positivity)
  intro p hp
  obtain ⟨hp,hc'⟩ := mem_filter.mp hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact (primes_iff ..).mpr ⟨hc',fun h' => hp' (Nat.le_of_dvd hu h'), hR hp⟩

theorem crossing (c : ℕ → ℕ → ℤ) (hc : ¬Summable (cost c)) (U t : ℕ) (hu : 0 < U)
    (v : ℕ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hs : b*(1+4*t) < 1/1000)
    (h : ∀ p, active c p → ¬p ∣ U → a/p ≤ v p ∧ v p ≤ b/p) :
    ∃ R > 2^(2^t), 1/12 ≤ ∑ p ∈ primes c U R, v p ∧
      (∑ p ∈ primes c U R, v p) ≤ 1/12+1/1000 ∧
      a * (∑ p ∈ primes c U R, (1:ℝ)/p) ≤ 1 := by
  have mass_le : ∀ R, a * (∑ p ∈ primes c U R, (1:ℝ)/p) ≤ ∑ p ∈ primes c U R, v p := by
    intro R;rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := (primes_iff ..).mp hp
    rw [← mul_div_assoc,mul_one]
    exact (h p h₁ h₂).1
  have ex : ∃ R, 1/12 ≤ ∑ p ∈ primes c U R, v p := by
    obtain ⟨R,hR⟩ := unbounded c hc U hu (1/12/a)
    exact ⟨R,le_trans (by rw [mul_comm];exact ((div_lt_iff₀ ha).mp hR).le) (mass_le R)⟩
  let R := Nat.find ex
  have hR : 1/12 ≤ ∑ p ∈ primes c U R, v p := Nat.find_spec ex
  have ht : 2^(2^t) < R := by
    by_contra! hl
    have hh := reciprocal_bound t (primes c U R) (by
      intro p hp
      obtain ⟨h₁,_,h₂⟩ := (primes_iff ..).mp hp
      exact ⟨h₁.1,h₂.trans hl⟩)
    have hg : ∑ p ∈ primes c U R, v p ≤ b*(1+4*t) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hh hb)
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨h₁,h₂,_⟩ := (primes_iff ..).mp hp
      rw [← mul_div_assoc,mul_one]
      exact (h p h₁ h₂).2
    linarith
  have hpos : 0 < R := lt_trans (by positivity) ht
  have hl : (∑ p ∈ primes c U (R-1), v p) < 1/12 :=
    not_le.mp (Nat.find_min ex (show R-1 < R by omega))
  have hr : R ∈ primes c U R := by
    by_contra hn
    have he : primes c U R = primes c U (R-1) := by
      ext p
      by_cases hp : p = R
      · subst p
        simp only [hn,false_iff,primes_iff]
        exact fun h' => (Nat.sub_lt hpos (by decide : 0 < 1)).not_ge h'.2.2
      rw [primes_iff,primes_iff,show p ≤ R - 1 ↔ p ≤ R by omega]
    rw [← he] at hl
    exact hl.not_ge hR
  have he : primes c U R = insert R (primes c U (R-1)) := by
    ext p;by_cases hp : p = R
    · subst p;simp [hr]
    simp only [mem_insert,hp,false_or,primes_iff,show p ≤ R-1 ↔ p ≤ R by omega]
  have hh : (∑ p ∈ primes c U R, v p) ≤ 1/12+1/1000 := by
    obtain ⟨h₁,h₂,_⟩ := (primes_iff ..).mp hr
    have h₃ : v R ≤ b := (h R h₁ h₂).2.trans (div_le_self hb (by exact_mod_cast h₁.1.pos))
    have hn : R ∉ primes c U (R-1) := fun h' => (Nat.sub_lt hpos (by decide : 0 < 1)).not_ge ((primes_iff ..).mp h').2.2
    rw [he,sum_insert hn]
    have h₄ : b < 1/1000 := lt_of_le_of_lt (le_mul_of_one_le_right hb (by simp)) hs
    linarith
  exact ⟨R,ht,hR,hh,(mass_le R).trans (hh.trans (by norm_num))⟩

end PrimePowersLambert
