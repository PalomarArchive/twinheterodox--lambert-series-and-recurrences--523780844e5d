module

public import PrimePairs.Sample

@[expose] public section
noncomputable section
namespace PrimePairs.Network
open Finset
open scoped Classical
open PrimeProducts (outside)

variable {α β : Type} [Fintype α] [Fintype β] {K H D Y N M L n p : ℕ} {G bad C : Finset ℕ}
    {T : α × β → Finset ℕ} {s : Network α β K H (base D G)}
    {a : β → ℕ} {m : α × β → ℕ} {x : α × β → Bool}

def arg (m : α × β → ℕ) (i : Pos α β K H) := m i.1 + (K+1+i.2.val)
omit [Fintype α] [Fintype β] in
theorem arg_pos (m : α × β → ℕ) (i : Pos α β K H) : 0 < arg m i := by unfold arg;omega

variable (hf : s.Fit n a m)
include hf

theorem Fit.rewrite (i : Pos α β K H) : s.factor i.1 * arg m i = n + s.atPos i := hf.eq _ _

theorem Fit.transfer {i : Pos α β K H} (hp : p ∈ (arg m i).primeFactors) :
    p ∣ n + s.atPos i := by
  rw [← hf.rewrite]
  exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hp).2.1 _

theorem Fit.disjoint {i : Pos α β K H} (hp : p ∈ (arg m i).primeFactors) :
    Nat.Coprime p s.step :=
  Nat.Coprime.of_dvd_left (Nat.mem_primeFactors.mp hp).2.1
    (hf.avoid i.1 (k:=K+1+i.2.val) (by omega) (by omega)).symm

theorem Fit.pull {i : Pos α β K H} (pr : p.Prime) (hc : p.Coprime s.step)
    (hd : p ∣ n + s.atPos i) : p ∈ (arg m i).primeFactors := by
  rw [← hf.rewrite] at hd
  exact Nat.mem_primeFactors.mpr ⟨pr, (Nat.Coprime.of_dvd_right
    (s.factor_dvd i.1) hc).dvd_mul_left.mp hd,(arg_pos _ _).ne'⟩

variable (hs : Sample s T bad C x n N L)
include hs

theorem Sample.bound (i : Pos α β K H) : arg m i ≤ N^2 :=
  (Nat.le_of_dvd (Nat.add_pos_right n (s.atPos_pos i))
    (by rw [← hf.rewrite];exact dvd_mul_left ..)).trans (hs.bounded i)

theorem Sample.forced (hg : primeSet G) (hc : Chosen (M:=M) s T Y bad C)
    {i : Pos α β K H} (hi : i.2.val = 0) (hx : x i.1 = true) :
    G ∪ T i.1 ⊆ (arg m i).primeFactors := by
  intro p hp
  rcases mem_union.mp hp with h|h
  · have hd : p ∣ base D G := (base_dvd hg (hg p h)).mpr (Or.inr h)
    refine hf.pull (hg p h) (Nat.Coprime.of_dvd_left hd s.clean.symm) ?_
    have he : s.atPos i ≡ K+1 [MOD base D G] := by
      unfold atPos
      rw [hi,add_zero]
      exact s.mod_base _ _
    exact ((he.add_left n).dvd_iff hd).mpr (hs.center _ h)
  have hd := hc.marked _ h
  exact hf.pull (free_primes _ _ _ _ (hc.freeSet hd)) (hc.stepClean _ hd)
    ((hs.pinned _ hd i).mpr ⟨hi,hx,h⟩)

theorem Sample.classify (hg : primeSet G) (hc : Chosen (M:=M) s T Y bad C)
    {i : Pos α β K H} (hp : p ∈ (arg m i).primeFactors) :
    p ∣ smallCenter D G + i.2.val ∨ p ∈ G ∨ active T x p i ∨
      (p ∈ outside (s.modulus C) (n+s.atPos i) ∧ D < p ∧ p ∉ bad) := by
  have pr := (Nat.mem_primeFactors.mp hp).1
  have ht := hf.transfer hp
  by_cases hl : p ≤ D
  · left
    have he := ((s.mod_base (K+1+i.2.val) i.1).of_dvd
      (show D.factorial ∣ base D G from dvd_mul_right ..)).add_left n
    rw [← add_assoc n] at he
    exact ((he.trans (hs.small.add_right _)).dvd_iff (pr.dvd_factorial.mpr hl)).mp ht
  by_cases h : p ∈ G
  · exact Or.inr (Or.inl h)
  by_cases h' : p ∈ C
  · exact Or.inr (Or.inr (Or.inl ((hs.pinned p h' i).mp ht)))
  have hc' : p.Coprime (s.modulus C) := by
    apply Nat.Coprime.mul_right
    · exact (hf.disjoint hp).mul_right (pr.coprime_iff_not_dvd.mpr
        fun hd => ((base_dvd hg pr).mp hd).elim hl h)
    exact pr.coprime_iff_not_dvd.mpr fun hd =>
      h' ((((free_primes _ _ _).sub hc.freeSet).dvd pr).mp hd)
  exact Or.inr (Or.inr (Or.inr ⟨mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨pr,ht,(Nat.add_pos_right n (s.atPos_pos i)).ne'⟩,
      pr.coprime_iff_not_dvd.mp hc'⟩,lt_of_not_ge hl,fun h => hs.blocks i p h hc' ht⟩))

end PrimePairs.Network
