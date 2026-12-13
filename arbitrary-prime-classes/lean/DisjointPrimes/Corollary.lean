module

public import DisjointPrimes.Pairs

@[expose] public section
noncomputable section
namespace DisjointPrimes
open PrimeClasses Finset
open scoped Classical

def same (R : Set ℕ) : ℝ :=
  ∑' t : {t : ℕ × ℕ | t.1 ∈ R ∧ t.2 ∈ R ∧ t.1 < t.2}, 1/((2:ℝ)^(t.val.1*t.val.2)-1)

def mixed (R B : Set ℕ) : ℝ :=
  ∑' t : {t : ℕ × ℕ | t.1 ∈ R ∧ t.2 ∈ B}, 1/((2:ℝ)^(t.val.1*t.val.2)-1)

variable {R B : Set ℕ}

theorem twoColors (disj : Disjoint R B) (hr : ∀ p ∈ R, Nat.Prime p)
    (hb : ∀ p ∈ B, Nat.Prime p) (hir : R.Infinite) (hib : B.Infinite)
    (r x y z : ℚ) (h : (r:ℝ) + x * same R + y * mixed R B + z * same B = 0) :
    r = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  let C : Bool → Set ℕ := fun i => if i then B else R
  have sep : separated C := by
    intro i j p h1 h2
    cases i <;> cases j
    · rfl
    · exact (Set.disjoint_left.mp disj h1 h2).elim
    · exact (Set.disjoint_left.mp disj h2 h1).elim
    · rfl
  have hp : primesOnly C := by rintro (_|_); exact hr; exact hb
  have hi : ∀ i, (C i).Infinite := by rintro (_|_); exact hir; exact hib
  let A := pattern false false
  let M := pattern false true
  let D := pattern true true
  have ha : same R = products C 2 A := by
    have eq : pairs C false false = {t : ℕ × ℕ | t.1 ∈ R ∧ t.2 ∈ R ∧ t.1 < t.2} := by
      ext t
      simp [pairs,C]
    unfold same
    rw [← eq]
    exact pairSum sep hp false false
  have hm : mixed R B = products C 2 M := by
    have eq : pairs C false true = {t : ℕ × ℕ | t.1 ∈ R ∧ t.2 ∈ B} := by
      ext t
      simp [pairs,C]
    unfold mixed
    rw [← eq]
    exact pairSum sep hp false true
  have hd : same B = products C 2 D := by
    have eq : pairs C true true = {t : ℕ × ℕ | t.1 ∈ B ∧ t.2 ∈ B ∧ t.1 < t.2} := by
      ext t
      simp [pairs,C]
    unfold same
    rw [← eq]
    exact pairSum sep hp true true
  have ham : A ≠ M := fun e => (by decide : (2:ℕ) ≠ 1) (congrFun e false)
  have had : A ≠ D := fun e => (by decide : (2:ℕ) ≠ 0) (congrFun e false)
  have hmd : M ≠ D := fun e => (by decide : (1:ℕ) ≠ 0) (congrFun e false)
  let I : Finset (Bool → ℕ) := {A,M,D}
  let q := fun k => if k = A then x else if k = M then y else z
  have hn : ∀ j ∈ I, j ≠ 0 := by
    simp only [I,mem_insert,mem_singleton]
    intro j hj e
    rcases hj with rfl | rfl | rfl
    · exact (by decide : (2:ℕ) ≠ 0) (congrFun e false)
    · exact (by decide : (1:ℕ) ≠ 0) (congrFun e false)
    · exact (by decide : (2:ℕ) ≠ 0) (congrFun e true)
  have ht : (r:ℝ) + ∑ k ∈ I, (q k:ℝ)*products C 2 k = 0 := by
    rw [ha,hm,hd] at h
    simpa [I,q,ham,had,hmd,ham.symm,had.symm,hmd.symm,add_assoc] using h
  obtain ⟨h0,hq⟩ := finiteClasses sep hp hi 2 I q r (by decide) hn ht
  exact ⟨h0,by simpa [q] using hq A (by simp [I]),
    by simpa [q,ham.symm] using hq M (by simp [I]),
    by simpa [q,had.symm,hmd.symm] using hq D (by simp [I])⟩

theorem mixedIrrational (disj : Disjoint R B) (hr : ∀ p ∈ R, Nat.Prime p)
    (hb : ∀ p ∈ B, Nat.Prime p) (hir : R.Infinite) (hib : B.Infinite) :
    Irrational (mixed R B) := by
  rintro ⟨q,hq⟩
  have h := twoColors disj hr hb hir hib (-q) 0 1 0 (by simp [hq])
  exact one_ne_zero h.2.2.1

end DisjointPrimes
