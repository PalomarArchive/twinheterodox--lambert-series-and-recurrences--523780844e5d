module

public import FormPrimes.Power.Selection

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

structure Patch (a : ℕ → ℤ) (r L : ℕ) (Z : ℝ) (M : ℕ) where
  g : ℕ → ℤ
  P : Finset ℕ
  E : Finset ℕ
  orbit : Orbit g P r L
  primes : P ⊆ window Z
  range : ∀ d ∈ E, 0 < d ∧ d ≤ L
  size : E.card ≤ M
  fixed : ∀ d, 0 < d → d ≤ L → a d ≠ g d → d ∈ E
  norm : ∀ C : ℕ, (∀ d, |a d| ≤ C) → ∀ d, |g d| ≤ C

variable {a : ℕ → ℤ} {r L M K n p : ℕ} {Z Y u : ℝ}

theorem change_mem :
    n ∈ changes a r p Y ↔ 0 < n ∧ (n:ℝ) ≤ Y ∧ a (p^r*n) ≠ a n := by
  rw [changes,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1.1,(Nat.le_floor_iff' (Nat.ne_of_gt h.1.1)).mp h.1.2,h.2⟩,
    fun h => ⟨⟨h.1,Nat.le_floor h.2.1⟩,h.2.2⟩⟩

theorem correct (hr : 0 < r) (hz : 1 < Z) (hy : (2*Z)^r*L ≤ Y)
    (hY : Y ≤ Z^K) (h : (few a r Z Y u).Nonempty) :
    ∃ B : Patch a r L Z ⌊u⌋₊, (few a r Z Y u).card ≤ B.P.card + ⌊u⌋₊*K := by
  let P := few a r Z Y u
  have hp : P ⊆ window Z := filter_subset ..
  let F (p) := marked P (changes a r p Y)
  have hm (p) (h' : p ∈ P) : (F p).card ≤ ⌊u⌋₊*K := by
    refine (budget_mark hp hz (K:=K) ?_).trans (Nat.mul_le_mul_right K
      (Nat.le_floor (mem_filter.mp h').2))
    intro n hn
    have hn' := change_mem.mp hn
    exact ⟨hn'.1,hn'.2.1.trans hY⟩
  obtain ⟨ρ,hρ,hc⟩ := average h F hm
  let O := P.filter (fun p => ρ ∈ F p)
  let Q := P \ O
  let E := (changes a r ρ Y).filter fun n => n ≤ L
  let g (n) := a (ρ^r*n)
  obtain ⟨hpr,_,hρ'⟩ := inWindow (hp hρ)
  have hs : Q ⊆ P := sdiff_subset
  have shape (n : ℕ) (hn : n ≤ L) : ((ρ^r*n:ℕ):ℝ) ≤ Y := by
    rw [Nat.cast_mul,Nat.cast_pow]
    exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hρ' _)
      (Nat.cast_le.mpr hn) (by positivity) (by positivity)) hy
  have hq : Orbit g Q r L := by
    refine ⟨fun p h' => (inWindow (hp (hs h'))).1,hr,?_⟩
    intro p h' n hn hl
    have h1 : n ≤ L := (Nat.le_mul_of_pos_left _
      (pow_pos (inWindow (hp (hs h'))).1.pos _)).trans hl
    unfold g
    rw [mul_left_comm]
    by_contra he
    have hm' : ρ^r*n ∈ changes a r p Y :=
      change_mem.mpr ⟨Nat.mul_pos (pow_pos hpr.pos _) hn,shape n h1,he⟩
    exact (mem_sdiff.mp h').2 (mem_filter.mpr ⟨hs h',marks hm' hρ
      ((dvd_pow_self _ hr.ne').trans (dvd_mul_right ..))⟩)
  refine ⟨⟨g,Q,E,hq,hs.trans hp,?_,?_,?_,fun C hC d => hC _⟩,
    (thin_down P O).trans (Nat.add_le_add_left hc _)⟩
  · intro d hd
    exact ⟨(change_mem.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  · exact (card_filter_le ..).trans (Nat.le_floor (mem_filter.mp hρ).2)
  intro d hd hL he
  have hd' : (d:ℝ) ≤ Y := (Nat.cast_le.mpr (Nat.le_mul_of_pos_left d (pow_pos hpr.pos r))).trans (shape d hL)
  exact mem_filter.mpr ⟨change_mem.mpr ⟨hd,hd',Ne.symm he⟩,hL⟩

end PowerClasses
