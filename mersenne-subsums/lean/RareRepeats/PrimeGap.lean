module

public import RareRepeats.Triple

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open Real Filter Topology

def primesTo (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter Nat.Prime

def theta (x : ℝ) := ∑ p ∈ primesTo x, log p

/-- The classical prime number theorem with an error smaller than x / log² x. -/
def PrimeEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, |theta x - x| * (log x)^2 ≤ ε * x

namespace Mesh

def Plenty (r : ℕ) : Prop := ∀ x y : ℝ,
  2^r ≤ x → y ≤ 4*2^r → 2^r ≤ 10000*(r:ℝ)^2*(y-x) →
  ∃ P : Finset ℕ, P.card = 5 ∧ ∀ p ∈ P, Nat.Prime p ∧ x < p ∧ (p:ℝ) ≤ y

variable {r : ℕ} {x y : ℝ}

theorem log_range (hr : 1 ≤ r) (hl : 2^r ≤ x) (hu : x ≤ 4*2^r) :
    r/2 ≤ log x ∧ log x ≤ 3*r := by
  have ht := log_le_log (by positivity : (0:ℝ) < 2^r) hl
  have hs := log_le_log ((by positivity : (0:ℝ) < 2^r).trans_le hl) hu
  rw [show (4:ℝ) * 2^r = 2^(r+2) by rw [pow_add];ring,log_pow] at hs
  rw [log_pow] at ht
  push_cast at hs
  have hlo := Screen.Sieve.log_two_lower
  have hhi := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have : (1:ℝ) ≤ r := by exact_mod_cast hr
  constructor <;> nlinarith

theorem many (hx : 0 < x) (hxy : x ≤ y) (hu : log y ≤ 3*r)
    (ht : 12*r < theta y - theta x) :
    ∃ P : Finset ℕ, P.card = 5 ∧ ∀ p ∈ P, Nat.Prime p ∧ x < p ∧ (p:ℝ) ≤ y := by
  have hs : primesTo x ⊆ primesTo y := by
    intro p hp
    obtain ⟨hl,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Ioc_subset_Ioc le_rfl (Nat.floor_mono hxy) hl,hp⟩
  let A := primesTo y \ primesTo x
  have ha (p) (hp : p ∈ A) : Nat.Prime p ∧ x < p ∧ (p:ℝ) ≤ y := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨h1,hp⟩ := mem_filter.mp h1
    obtain ⟨h3,h4⟩ := mem_Ioc.mp h1
    refine ⟨hp,?_,(Nat.le_floor_iff (hx.le.trans hxy)).mp h4⟩
    by_contra! he
    exact h2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h3,(Nat.le_floor_iff hx.le).mpr he⟩,hp⟩)
  have hc : 5 ≤ A.card := by
    by_contra! hn
    have hh : theta y - theta x = ∑ p ∈ A, log p :=
      sub_eq_of_eq_add (sum_sdiff hs).symm
    have hb : (∑ p ∈ A, log p) ≤ ∑ _ ∈ A, 3*(r:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      exact (log_le_log (by exact_mod_cast (ha p hp).1.pos) (ha p hp).2.2).trans hu
    rw [sum_const,nsmul_eq_mul] at hb
    have : (A.card:ℝ) ≤ 4 := by exact_mod_cast (show A.card ≤ 4 by omega)
    nlinarith
  obtain ⟨P,hp,hc⟩ := exists_subset_card_eq hc
  exact ⟨P,hc,fun p h => ha p (hp h)⟩

end Mesh
end RareRepeats
