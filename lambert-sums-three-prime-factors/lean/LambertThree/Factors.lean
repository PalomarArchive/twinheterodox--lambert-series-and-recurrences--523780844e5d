module

public import LambertThree.Sample

@[expose] public section
noncomputable section
namespace LambertThree.Frame
open PrimePairs Finset
open scoped Classical
open PrimeProducts (outside)

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {K H D Y N M L n p : ℕ} {G bad C : Finset ℕ}
    {T : (α × β) × γ → Finset ℕ} {s : Frame α β γ K H (modulusBase D G)}
    {c : γ → ℕ} {a : γ → β → ℕ} {m : (α × β) × γ → ℕ} {x : (α × β) × γ → Bool}

def arg (m : (α × β) × γ → ℕ) (i : Pos α β γ K H) := m i.1 + (K+1+i.2.val)
omit [Fintype α] [Fintype β] [Fintype γ] in
theorem arg_pos (m : (α × β) × γ → ℕ) (i : Pos α β γ K H) : 0 < arg m i := by unfold arg;omega

variable (hf : s.Fit n c a m)
include hf

theorem Fit.rewrite (i : Pos α β γ K H) : s.factor i.1 * arg m i = n + s.atPos i := hf.eq _ _

theorem Fit.transfer {i : Pos α β γ K H} (hp : p ∈ (arg m i).primeFactors) :
    p ∣ n + s.atPos i := by
  rw [← hf.rewrite]
  exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hp).2.1 _

theorem Fit.disjoint {i : Pos α β γ K H} (hp : p ∈ (arg m i).primeFactors) :
    Nat.Coprime p s.step :=
  Nat.Coprime.of_dvd_left (Nat.mem_primeFactors.mp hp).2.1
    (hf.avoid i.1 (k:=K+1+i.2.val) (by omega) (by omega)).symm

theorem Fit.pull {i : Pos α β γ K H} (hc : p.Coprime s.step)
    (hd : p^3 ∣ n + s.atPos i) : p^3 ∣ arg m i := by
  rw [← hf.rewrite] at hd
  exact ((Nat.Coprime.of_dvd_right (s.factor_dvd i.1) hc).pow_left 3).dvd_mul_left.mp hd

variable (hs : Sample s T bad C x n N L)
include hs

theorem Sample.bound (i : Pos α β γ K H) : arg m i ≤ N^2 :=
  (Nat.le_of_dvd (Nat.add_pos_right n (s.atPos_pos i))
    (by rw [← hf.rewrite];exact dvd_mul_left ..)).trans (hs.bounded i)

theorem Sample.forced (hg : primeSet G) (hc : Chosen (M:=M) s T Y bad C)
    {i : Pos α β γ K H} (hi : i.2.val = 0) (hx : x i.1 = true) :
    ∀ p ∈ G ∪ T i.1, p^3 ∣ arg m i := by
  intro p hp
  rcases mem_union.mp hp with h|h
  · have hd : p^3 ∣ modulusBase D G := pow_dvd_pow_of_dvd ((PrimePairs.base_dvd hg (hg p h)).mpr (Or.inr h)) 3
    refine hf.pull (Nat.Coprime.of_dvd_left ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans hd) s.clean.symm) ?_
    have he : s.atPos i ≡ K+1 [MOD modulusBase D G] := by
      unfold atPos
      rw [hi,add_zero]
      exact s.mod_base _ _
    exact ((he.add_left n).dvd_iff hd).mpr (hs.center _ h)
  have hd := hc.marked _ h
  exact hf.pull (hc.stepClean _ hd)
    ((hs.pinned _ hd i).2 ⟨hi,hx,h⟩)

theorem Sample.classify (hg : primeSet G) (hc : Chosen (M:=M) s T Y bad C)
    {i : Pos α β γ K H} (hp : p ∈ (arg m i).primeFactors) :
    p ∣ centerValue D G + i.2.val ∨ p ∈ G ∨ active T x p i ∨
      (p ∈ outside (s.modulus C) (n+s.atPos i) ∧ D < p ∧ p ∉ bad) := by
  have pr := (Nat.mem_primeFactors.mp hp).1
  have ht := hf.transfer hp
  by_cases hl : p ≤ D
  · left
    have he := ((s.mod_base (K+1+i.2.val) i.1).of_dvd
      (show D.factorial ∣ modulusBase D G from (dvd_mul_right ..).trans (base3_dvd ..))).add_left n
    rw [← add_assoc n] at he
    exact ((he.trans (hs.small.add_right _)).dvd_iff (pr.dvd_factorial.mpr hl)).mp ht
  by_cases h : p ∈ G
  · exact Or.inr (Or.inl h)
  by_cases h' : p ∈ C
  · exact Or.inr (Or.inr (Or.inl ((hs.pinned p h' i).1 ht)))
  have hc' : p.Coprime (s.modulus C) := by
    apply Nat.Coprime.mul_right
    · exact (hf.disjoint hp).mul_right ((pr.coprime_iff_not_dvd.mpr
        fun hd => ((PrimePairs.base_dvd hg pr).mp hd).elim hl h).pow_right 3)
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hq' := free_primes _ _ _ _ (hc.freeSet hq)
    exact ((Nat.coprime_primes pr hq').mpr (by rintro rfl;contradiction)).pow_right _
  exact Or.inr (Or.inr (Or.inr ⟨mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨pr,ht,(Nat.add_pos_right n (s.atPos_pos i)).ne'⟩,
      pr.coprime_iff_not_dvd.mp hc'⟩,lt_of_not_ge hl,fun h => hs.blocks i p h hc' ht⟩))

end LambertThree.Frame
