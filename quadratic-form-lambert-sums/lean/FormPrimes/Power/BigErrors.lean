module

public import FormPrimes.Power.ErrorTests

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


open Real Draws
variable {P E : Finset ℕ} {Q k l a D h t e : ℕ} {F Z B σ C : ℝ}

structure ErrorBound (P : Finset ℕ) (Q k l a D h : ℕ) (F Z B σ C : ℝ) : Prop where
  windowed : P ⊆ window Z
  large : 1 < Z
  nonempty : P.Nonempty
  digits : l ≤ k
  height : (2*Z)^l ≤ F
  threshold : 2 ≤ a
  cap : (a:ℝ)^2 ≤ F
  positive : 0 < D
  budget : 0 ≤ B
  small : 0 ≤ σ
  cost : ∀ n : ℕ, 0 < n → Sieve.weight (4*D) n ≤ C*(n:ℝ)^(1/4:ℝ)
  medium : C*B ≤ σ*√a
  big : 2*(D:ℝ)*↑(l^l:ℕ)*(2*Q.totient) ≤ σ*(P.card:ℝ)^l
  size : (P.card:ℝ)^k ≤ 2*Q.totient*(slice P k Q h).card

theorem ErrorBound.test (H : ErrorBound P Q k l a D h F Z B σ C)
    (u : Law (slice P k Q h) result Q F B) (Y : RowPoly D) (he : 0 < e)
    (hq : e.Coprime Q) (hp : ∀ p ∈ P, Nat.Coprime p e)
    (ha : ∃ s, Y.lead = t*s ∧ e.Coprime s) (hl : a ≤ errorPart e t) :
    (((slice P k Q h).filter fun v => e ∣ (Y.value (result v)).natAbs).card:ℝ) ≤
      σ*(slice P k Q h).card := by
  obtain ⟨d,hd,hm,hr⟩ := chunk H.threshold hl
  have hd' := hd.trans (errorPart_dvd ..)
  have hs : ((slice P k Q h).filter fun v => e ∣ (Y.value (result v)).natAbs) ⊆
      ((slice P k Q h).filter fun v => d ∣ Y.trimmed (result v)) := by
    intro v hv
    have hh := mem_filter.mp hv
    exact mem_filter.mpr ⟨hh.1,hd.trans (Y.reduce_error he ha hh.2)⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  by_cases hf : (d:ℝ) ≤ F
  · refine medium_error u Y H.positive H.budget H.cost H.medium H.small
      (by have := H.threshold;omega) hm hf (hq.of_dvd_left hd') ?_
    intro v _
    exact Nat.coprime_prod_left_iff.mpr fun i _ => (hp _ (v i).property).of_dvd_right hd'
  have pp := hr.resolve_right fun h => hf (le_trans (by exact_mod_cast h) H.cap)
  exact high_error H.windowed H.large H.nonempty H.digits (H.height.trans_lt (lt_of_not_ge hf))
    (fun p h => (hp p h).of_dvd_right hd') H.positive pp Y H.size H.big

end PowerClasses
