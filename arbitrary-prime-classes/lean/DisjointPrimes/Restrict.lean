module

public import PrimeClasses.Independence

@[expose] public section
noncomputable section
namespace DisjointPrimes
open PrimeClasses Finset
open scoped Classical

variable {ι : Type} {C : ι → Set ℕ}

/-- The finite case, with no size condition on the classes other than infinitude. -/
theorem finiteClasses [Fintype ι] (sep : separated C) (hp : primesOnly C)
    (hi : ∀ i, (C i).Infinite) (b : ℕ) (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) (r : ℚ)
    (hb : 2 ≤ b) (hj : ∀ j ∈ I, j ≠ 0)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products C b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 :=
  independent sep hp hi b I q r hb hj h

/-- Classes omitted from a pattern cannot occur among its prime factors. -/
theorem restrictLayer (sep : separated C) (S : Finset ι) (j : ι → ℕ)
    (hj : ∀ i, i ∉ S → j i = 0) (n : ℕ) :
    layer (fun i : S => C i) (fun i : S => j i) n ↔ layer C j n := by
  constructor
  · rintro ⟨hs,hf,hc⟩
    refine ⟨hs, fun p hp => ?_, ?_⟩
    · obtain ⟨i,hi⟩ := hf p hp
      exact ⟨i,hi⟩
    funext i
    by_cases hi : i ∈ S
    · exact congrFun hc ⟨i,hi⟩
    rw [hj i hi,counts,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    obtain ⟨i',hi'⟩ := hf p hm
    exact hi ((sep i' i p hi' hp) ▸ i'.property)
  rintro ⟨hs,hf,hc⟩
  refine ⟨hs, fun p hp => ?_, funext fun i => congrFun hc i.val⟩
  obtain ⟨i,hi⟩ := hf p hp
  have h : i ∈ S := by
    by_contra hn
    have hpos : 0 < counts C n i := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hi⟩⟩
    rw [hc,hj i hn] at hpos
    exact Nat.lt_irrefl _ hpos
  exact ⟨⟨i,h⟩,hi⟩

/-- This includes the countable case. Only a finite union of finite supports matters. -/
theorem allClasses (sep : separated C) (hp : primesOnly C)
    (hi : ∀ i, (C i).Infinite) (b : ℕ) (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) (r : ℚ)
    (hb : 2 ≤ b) (hj : ∀ j ∈ I, j ≠ 0) (hs : ∀ j ∈ I, (Function.support j).Finite)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products C b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by
  let S := I.attach.biUnion fun j => (hs j.val j.property).toFinset
  let C' := fun i : S => C i
  let cut := fun (j : ι → ℕ) (i : S) => j i
  let fill := fun (k : S → ℕ) (i : ι) => if hi : i ∈ S then k ⟨i,hi⟩ else 0
  have hz : ∀ j ∈ I, ∀ i, i ∉ S → j i = 0 := by
    intro j hji i hn
    by_contra hne
    exact hn (mem_biUnion.mpr ⟨⟨j,hji⟩,mem_attach _ _,(hs j hji).mem_toFinset.mpr hne⟩)
  have back : ∀ j ∈ I, fill (cut j) = j := by
    intro j hji
    funext i
    by_cases hmem : i ∈ S
    · simp [fill,cut,hmem]
    simp [fill,hmem,hz j hji i hmem]
  have inj : Set.InjOn cut (I : Set (ι → ℕ)) :=
    fun j hj k hk he => (back j hj).symm.trans ((congrArg fill he).trans (back k hk))
  have cutnz : ∀ k ∈ I.image cut, k ≠ 0 := by
    intro k hk
    obtain ⟨j,hji,rfl⟩ := mem_image.mp hk
    intro hzero
    apply hj j hji
    rw [← back j hji,hzero]
    funext i
    simp [fill]
  have sep' : separated C' := fun i k p hp hk => Subtype.ext (sep i k p hp hk)
  have sum : (r:ℝ) + ∑ k ∈ I.image cut, (q (fill k):ℝ)*products C' b k = 0 := by
    rw [sum_image inj]
    refine Eq.trans (congrArg ((r:ℝ) + ·) (sum_congr rfl ?_)) h
    intro j hji
    rw [back j hji]
    congr 1
    unfold products
    apply tsum_congr
    intro n
    simp only [C',cut,restrictLayer sep S j (hz j hji) n]
  obtain ⟨hr,hq⟩ := finiteClasses sep' (fun i => hp i) (fun i => hi i) b
    (I.image cut) (fun k => q (fill k)) r hb cutnz sum
  refine ⟨hr,fun j hji => ?_⟩
  simpa only [back j hji] using hq (cut j) (mem_image_of_mem _ hji)

end DisjointPrimes
