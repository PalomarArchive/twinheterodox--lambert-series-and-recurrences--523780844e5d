module

public import FormPrimes.Isolate

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

open Filter Topology

def proportion (E : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Nat.primesLE N).filter E).card:ℝ) / N.primeCounting

def PositiveDensity (E : ℕ → Prop) :=
  ∃ ρ : ℝ, 0 < ρ ∧ Tendsto (proportion E) atTop (𝓝 ρ)

variable {E D : ℕ → Prop}

theorem bounded_difference (h : ∀ᶠ p : ℕ in atTop, p.Prime → (E p ↔ D p)) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ N, proportion E N - f N ≤ proportion D N ∧ proportion D N ≤ proportion E N + f N := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  have hx : Tendsto (fun N : ℕ => (N.primeCounting:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  refine ⟨fun N => (K:ℝ) / N.primeCounting,tendsto_const_nhds.div_atTop hx,?_⟩
  intro N
  have aux (P Q : ℕ → Prop) (hp : ∀ p ≥ K, Nat.Prime p → P p → Q p) :
      proportion P N ≤ proportion Q N + (K:ℝ) / N.primeCounting := by
    have hs : (Nat.primesLE N).filter P ⊆ (Nat.primesLE N).filter Q ∪ range K := by
      intro p he
      obtain ⟨h1,h2⟩ := mem_filter.mp he
      rcases lt_or_ge p K with h3|h3
      · exact mem_union_right _ (mem_range.mpr h3)
      exact mem_union_left _ (mem_filter.mpr ⟨h1,hp p h3 (Nat.mem_primesLE.mp h1).2 h2⟩)
    unfold proportion
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := (card_le_card hs).trans (card_union_le ..)
    rw [card_range] at hh
    exact_mod_cast hh
  exact ⟨sub_le_iff_le_add.mpr (aux E D (fun p hp hq => (hK p hp hq).mp)),
    aux D E (fun p hp hq => (hK p hp hq).mpr)⟩

theorem PositiveDensity.change (h : PositiveDensity E)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → (E p ↔ D p)) : PositiveDensity D := by
  obtain ⟨ρ,hρ,hr⟩ := h
  obtain ⟨f,hf,hle⟩ := bounded_difference he
  refine ⟨ρ,hρ,?_⟩
  have h1 := hr.sub hf
  have h2 := hr.add hf
  rw [sub_zero] at h1
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => (hle n).1) (fun n => (hle n).2)

theorem PositiveDensity.large (h : PositiveDensity E) (M : ℕ) :
    ∃ p > M, p.Prime ∧ E p := by
  have he : PositiveDensity (fun p => M < p ∧ E p) := by
    apply h.change
    filter_upwards [eventually_gt_atTop M] with p hp
    simp [hp]
  obtain ⟨ρ,hρ,hr⟩ := he
  obtain ⟨N,hN⟩ := (hr.eventually (lt_mem_nhds hρ)).exists
  by_contra! hn
  have ht : @Finset.filter ℕ (fun p => M < p ∧ E p) (Classical.decPred _) (Nat.primesLE N) = ∅ := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,notMem_empty,iff_false]
    exact fun h' => hn p h'.2.1 h'.1.2 h'.2.2
  change 0 < proportion _ N at hN
  unfold proportion at hN
  simp [ht] at hN
end FormPrimes
