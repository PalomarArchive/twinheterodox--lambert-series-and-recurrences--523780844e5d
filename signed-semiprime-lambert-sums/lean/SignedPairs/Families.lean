module

public import SignedPairs.Criterion

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset


variable {ι : Type} {b : ℕ}

/-- Corollary 2, first part. -/
theorem symmetric_difference (hb : 2 ≤ b) (E F : Set ℕ)
    (he : ∀ i ∈ E, admissible i) (hf : ∀ i ∈ F, admissible i) :
    (∃ q : ℚ, (q:ℝ) = series b E - series b F) ↔ ((E \ F) ∪ (F \ E)).Finite :=
  difference (signed_pairs hb) E F he hf

theorem relation (hb : 2 ≤ b) (E : ι → Set ℕ) (he : ∀ i n, n ∈ E i → admissible n)
    (hi : ∀ i, (E i).Infinite) (hd : ∀ i j, i ≠ j → (E i ∩ E j).Finite)
    (I : Finset ι) (w : ι → ℚ) (r : ℚ) (h : (∑ i ∈ I, w i • series b (E i)) = (r:ℝ)) :
    ∀ i ∈ I, w i = 0 := by
  obtain ⟨D,z,hn,hz⟩ := PrimeWords.denominators I w
  have hq : (((D:ℚ)*r:ℚ):ℝ) = ∑ i : ↥I, (z i:ℝ) * series b (E i) := by
    rw [sum_coe_sort I (fun i => (z i:ℝ) * series b (E i)),Rat.cast_mul,
      Rat.cast_intCast,← h,mul_sum]
    exact sum_congr rfl (fun i hi => by rw [hz i hi,Rat.smul_def,mul_assoc])
  have zero := independent (signed_pairs hb) (fun i : ↥I => E i)
    (fun i => he i) (fun i => hi i)
    (fun i j hij => hd i j (fun e => hij (Subtype.ext e))) (fun i => z i) _ hq
  intro i hI
  have heq := hz i hI
  rw [show z i = 0 from zero ⟨i,hI⟩,Int.cast_zero] at heq
  simpa [hn] using heq.symm

/-- Corollary 2, including one and an arbitrary almost disjoint family. -/
theorem almost_disjoint (hb : 2 ≤ b) (E : ι → Set ℕ) (he : ∀ i n, n ∈ E i → admissible n)
    (hi : ∀ i, (E i).Infinite) (hd : ∀ i j, i ≠ j → (E i ∩ E j).Finite) :
    LinearIndependent ℚ (fun o : Option ι => o.casesOn' (1:ℝ) (fun i => series b (E i))) := by
  have h : LinearIndependent ℚ (fun i => series b (E i)) := by
    rw [linearIndependent_iff']
    exact fun I w h => relation hb E he hi hd I w 0 (by simpa using h)
  apply h.option
  intro hm
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  have hz := relation hb E he hi hd c.support c 1 (by simpa [Finsupp.sum] using hc)
  have hh : c = 0 := by
    ext i
    by_cases hi : c i = 0
    · exact hi
    exact hz i (Finsupp.mem_support_iff.mpr hi)
  simp [hh] at hc

end SignedPairs
