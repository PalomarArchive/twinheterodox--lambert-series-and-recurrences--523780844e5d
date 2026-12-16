module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset
open scoped Classical

def penalty {d : ℕ} (good x : Fin d → Bool) : ℕ :=
  ∏ i, if x i = good i then 1 else 2

def shift (b : Bool) : ℝ := if b then 1/2 else 0

def admissible (n : ℕ) := n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q

def channel (b : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℝ := (a n : ℝ) / ((b:ℝ)^n-1)

def bit (E : Set ℕ) (n : ℕ) : ℤ := if n ∈ E then 1 else 0

def series (b : ℕ) (E : Set ℕ) := ∑' n, channel b (bit E) n

/-- The bounded integer criterion in Theorem 1, including convergence. -/
def criterion (b : ℕ) : Prop := ∀ a : ℕ → ℤ,
  (∀ n, a n ≠ 0 → admissible n) → (∃ C : ℕ, ∀ n, (a n).natAbs ≤ C) →
  Summable (channel b a) ∧
  ((∃ q : ℚ, (q:ℝ) = ∑' n, channel b a n) ↔ (Function.support a).Finite)

-- proofs
theorem mass {d : ℕ} (good : Fin d → Bool) :
    (∑ x, penalty good x) = 3^d := by
  unfold penalty
  rw [← Fintype.prod_sum (fun i b => if b = good i then (1:ℕ) else 2)]
  have h (i : Fin d) : (∑ b : Bool, if b = good i then (1:ℕ) else 2) = 3 := by
    cases good i <;> decide
  simp only [h,prod_const,card_univ,Fintype.card_fin]

theorem common_bits {ι : Type} [Fintype ι] {d t : ℕ} (good : ι → Fin d → Bool)
    (small : Fintype.card ι * 3^d < 2^d * 2^(d-t)) :
    ∃ x : Fin d → Bool, ∀ a, t ≤ #{i | x i = good a i} := by
  have bound : (∑ x : Fin d → Bool, ∑ a, penalty (good a) x) <
      ∑ _x : Fin d → Bool, 2^(d-t) := by
    rw [sum_comm]
    simpa [mass,Fintype.card_fun] using small
  by_contra! h
  apply bound.not_ge
  apply sum_le_sum
  intro x _
  obtain ⟨a,ha⟩ := h x
  apply le_trans _ (single_le_sum (f:=fun i => penalty (good i) x)
    (fun _ _ => Nat.zero_le _) (mem_univ a))
  unfold penalty
  rw [prod_ite]
  simp only [prod_const,one_pow,one_mul]
  apply Nat.pow_le_pow_right (by decide)
  have c := card_filter_add_card_filter_not (s:=univ) (fun i => x i = good a i)
  rw [card_univ,Fintype.card_fin] at c
  omega

theorem half_separation (a : ℝ) :
    ∃ b : Bool, ∀ z : ℤ, 1/4 ≤ |a + shift b - z| := by
  by_contra! h
  obtain ⟨m,hm⟩ := h false
  obtain ⟨n,hn⟩ := h true
  simp only [shift, Bool.false_eq_true, ↓reduceIte, add_zero,abs_lt] at hm hn
  have h1 : (m:ℝ) < n := by linarith
  have h2 : (n:ℝ) < (m:ℝ)+1 := by linarith
  have h3 : m < n := by exact_mod_cast h1
  have h4 : n < m+1 := by exact_mod_cast h2
  omega

/-- A single vector of bits works against the entire list and every possible
choice of nearest integers. Taking d = 4t gives the average distance 1/16. -/
theorem universal_shift {ι : Type} [Fintype ι] {d t : ℕ} (A : ι → Fin d → ℝ)
    (small : Fintype.card ι * 3^d < 2^d * 2^(d-t)) :
    ∃ x : Fin d → Bool, ∀ a, ∀ z : Fin d → ℤ,
      (t:ℝ)/4 ≤ ∑ i, |A a i + shift (x i) - z i| := by
  choose good hg using fun a i => half_separation (A a i)
  obtain ⟨x,hx⟩ := common_bits good small
  refine ⟨x,fun a z => ?_⟩
  let S := univ.filter (fun i => x i = good a i)
  calc
    _ ≤ (S.card:ℝ)/4 := by gcongr; exact hx a
    _ = ∑ _i ∈ S, (1:ℝ)/4 := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ S, |A a i + shift (x i) - z i| := by
      apply sum_le_sum
      intro i hi
      rw [(mem_filter.mp hi).2]
      exact hg a i (z i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => abs_nonneg _)

private theorem sumBit {b : ℕ} (h : criterion b) {E : Set ℕ} (he : ∀ i ∈ E, admissible i) :
    Summable (channel b (bit E)) := by
  apply (h _ ?_ ?_).1
  · intro i hi
    exact he i (by by_contra he'; simp [bit,he'] at hi)
  · exact ⟨1,fun n => by unfold bit; split <;> decide⟩

/-- Set difference assertion of Corollary 2, conditional on Theorem 1. -/
theorem difference {b : ℕ} (hb : criterion b) (E F : Set ℕ)
    (he : ∀ i ∈ E, admissible i) (hf : ∀ i ∈ F, admissible i) :
    (∃ q : ℚ, (q:ℝ) = series b E - series b F) ↔ ((E \ F) ∪ (F \ E)).Finite := by
  let a := fun i => bit E i - bit F i
  have hsupport : Function.support a = (E \ F) ∪ (F \ E) := by
    ext i
    by_cases e : i ∈ E <;> by_cases f : i ∈ F <;>
      simp [Function.mem_support,a,bit,e,f]
  have ha : ∀ n, a n ≠ 0 → admissible n := by
    intro n hn
    have : n ∈ Function.support a := hn
    rw [hsupport] at this
    exact this.elim (fun t => he n t.1) (fun t => hf n t.1)
  have hm : ∃ C : ℕ, ∀ n, (a n).natAbs ≤ C := by
    refine ⟨1,fun n => ?_⟩
    unfold a bit
    split <;> split <;> decide
  rw [← hsupport,← (hb a ha hm).2,series,series,← (sumBit hb he).tsum_sub (sumBit hb hf)]
  simp only [channel,a,Int.cast_sub,sub_div]

/-- Integer relations on a finite almost disjoint family. Rational relations
reduce to these by clearing the coefficients' denominators. -/
theorem independent {b : ℕ} (hb : criterion b) {ι : Type} [Fintype ι]
    (E : ι → Set ℕ) (he : ∀ i n, n ∈ E i → admissible n)
    (hi : ∀ i, (E i).Infinite) (hd : ∀ i j, i ≠ j → (E i ∩ E j).Finite)
    (c : ι → ℤ) (r : ℚ) (eq : (r:ℝ) = ∑ i, (c i : ℝ) * series b (E i)) :
    ∀ i, c i = 0 := by
  let a := fun n => ∑ i, c i * bit (E i) n
  have hs : ∀ n, a n ≠ 0 → admissible n := by
    intro n hn
    by_contra h
    exact hn (sum_eq_zero fun i _ => by simp [bit,show n ∉ E i from fun t => h (he i n t)])
  have hu : ∃ C : ℕ, ∀ n, (a n).natAbs ≤ C := by
    refine ⟨∑ i, (c i).natAbs,fun n => ?_⟩
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs, Nat.cast_sum]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro i _
    unfold bit
    split <;> simp
  have hr : (r:ℝ) = ∑' n, channel b a n := by
    rw [eq]
    simp only [series,← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (s:=univ)
      (f:=fun i n => (c i : ℝ) * channel b (bit (E i)) n)
      (fun i _ => (sumBit hb (he i)).mul_left _)]
    apply tsum_congr
    intro n
    simp [channel,a,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  have hf := (hb a hs hu).2.mp ⟨r,hr⟩
  intro i
  by_contra hc
  let J := (univ : Finset ι).erase i
  have ht : (⋃ j ∈ J, E i ∩ E j).Finite :=
    J.finite_toSet.biUnion (fun j hj => hd i j (mem_erase.mp hj).1.symm)
  apply hi i
  apply (hf.union ht).subset
  intro n hn
  by_cases h : n ∈ ⋃ j ∈ J, E i ∩ E j
  · exact Or.inr h
  left
  change a n ≠ 0
  unfold a
  rw [sum_eq_single i]
  · simpa [bit,hn]
  · intro j _ hji
    have hn' : n ∉ E j := fun hj => h (Set.mem_iUnion₂.mpr
      ⟨j,mem_erase.mpr ⟨hji,mem_univ j⟩,hn,hj⟩)
    simp [bit,hn']
  · simp

end SignedPairs
