module

public import FormPrimes.Inertia

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

open Filter PowerClasses

def pattern (Q T : Finset ℕ) (n : ℕ) : Bool :=
  decide (∀ q ∈ Q, represented q n = true ↔ q ∈ T)

theorem selected_pattern (Q T : Finset ℕ) : Selected (pattern Q T) := by
  refine ⟨1,Q.image plain,one_pos,?_⟩
  intro n k _ _ _ h
  have hm (q : ℕ) (hq : q ∈ Q) : represented q n = true ↔ represented q k = true := by
    simpa only [plain_iff] using h (plain q) (mem_image_of_mem _ hq)
  apply Bool.eq_iff_iff.mpr
  simp only [pattern,decide_eq_true_eq]
  exact forall_congr' (fun q => forall_congr' fun hq => iff_congr (hm q hq) Iff.rfl)

variable {G : Type} [Group G] [Fintype G] {Q : Finset ℕ}
  {U I : ℕ → Subgroup G} {fr : ℕ → G}

theorem pattern_density (ho : Odds Q) (hr : Ramification Q U I)
    (hc : ChebClasses fr) (hx : Cox Q U fr) (T : Finset ℕ) :
    PositiveDensity (fun p => pattern Q T p = true) := by
  apply (disposition_density ho hr hc T).change
  filter_upwards [(eventually_all_finset Q).mpr hx] with p hp
  intro hpr
  simp only [disposition,pattern,decide_eq_true_eq]
  exact forall_congr' (fun q => forall_congr' fun hq => iff_congr (hp q hq hpr).symm Iff.rfl)

theorem pattern_isolate (ho : Odds Q) (hr : Ramification Q U I)
    (hc : ChebClasses fr) (hx : Cox Q U fr) : Isolate (fun T => T ⊆ Q) (pattern Q) := by
  intro t ht T hT M hM
  obtain ⟨p,hp,hpr,hy⟩ := (pattern_density ho hr hc hx T).large M
  refine ⟨p,hpr.pos,(Nat.coprime_of_lt_prime hM.ne' hp hpr).symm,hy,?_⟩
  intro S hS hn
  have hh : pattern Q S p ≠ true := by
    intro he
    apply hn
    simp only [pattern,decide_eq_true_eq] at he hy
    ext q
    by_cases hq : q ∈ Q
    · exact (he q hq).symm.trans (hy q hq)
    exact iff_of_false (fun h => hq (ht S hS h)) (fun h => hq (ht T hT h))
  exact Bool.eq_false_iff.mpr hh

theorem pattern_independence {F : Filter ℕ} {b : ℕ} {C : ℝ} (H : LargeSieve C)
    (hC : 1 ≤ C) (h : ChebSplit F) (hc : Cyclotomic F) (hr : NarrowRay F) (hb : 2 ≤ b)
    (ho : Odds Q) (hi : Ramification Q U I) (hch : ChebClasses fr) (hx : Cox Q U fr) :
    Independent b (fun T => T ⊆ Q) (pattern Q) :=
  independent H hC h hc hr hb (fun T _ => selected_pattern Q T) (pattern_isolate ho hi hch hx)
end FormPrimes
