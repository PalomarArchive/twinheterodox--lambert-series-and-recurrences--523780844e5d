module

public import PrimeClasses.Obstruction

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset Filter
open scoped Classical
open PrimeProducts (tower tower_step)

variable {ι : Type} [Fintype ι] {C : ι → Set ℕ}

omit [Fintype ι] in
theorem pool_mono (C : ι → Set ℕ) (D : ℕ) {P Q : ℕ} (i : ι) (h : P ≤ Q) :
    (pool C D P i).card ≤ (pool C D Q i).card :=
  card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right h))

def endpoint (n g : ℕ) := scale (64^n) g

theorem enlarge (n g : ℕ) (hg : 0 < g) :
    (tower (endpoint n g) 32)^2 ≤ tower (endpoint (n+1) g) 1 := by
  have hv : endpoint (n+1) g = (endpoint n g)^64 := by
    unfold endpoint scale
    rw [← pow_mul,pow_succ 64 n]
    ring_nf
  rw [hv,tower,tower,pow_one,← pow_mul]
  have h₂ : 2 ≤ (endpoint n g)^32 := by
    have hg := hg.ne'
    have hh : 2 ≤ endpoint n g := by
      unfold endpoint scale
      exact Nat.le_self_pow (by positivity) _
    exact hh.trans (Nat.le_self_pow (by decide) _)
  apply Nat.pow_le_pow_right (by decide)
  rw [show 64 = 32+32 by decide,pow_add]
  exact Nat.mul_le_mul_left _ h₂

theorem retest (g : ℕ) (hg : 0 < g) (i : ι) (h : amount g * amount g ≤
    (pool C (wall g) (tower (endpoint 1 g) 1) i).card) :
    ∃ U : Finset ι, i ∈ U ∧ Supply C U (wall g) (endpoint U.card g) (amount g) := by
  by_contra! hn
  have step (k : ℕ) : ∃ U : Finset ι, i ∈ U ∧ U.card = k+1 ∧
      ∀ j ∈ U, amount g * amount g ≤ (pool C (wall g) (tower (endpoint U.card g) 1) j).card := by
    induction k with
    | zero =>
      refine ⟨{i},by simp,by simp,?_⟩
      simpa using h
    | succ k ih =>
      obtain ⟨U,hi,hu,hU⟩ := ih
      have hh := hn U hi
      have he : ¬∀ j, j ∉ U → (pool C (wall g) ((tower (endpoint U.card g) 32)^2) j).card ≤
          amount g * amount g := fun hf => hh ⟨hU,hf⟩
      push Not at he
      obtain ⟨j,hj,hj'⟩ := he
      refine ⟨insert j U,mem_insert_of_mem hi,by rw [card_insert_of_notMem hj,hu],?_⟩
      rw [card_insert_of_notMem hj]
      intro l hl
      have hx := pool_mono C (wall g) l (enlarge U.card g hg)
      rcases mem_insert.mp hl with rfl | hl'
      · exact hj'.le.trans hx
      have h₁ : tower (endpoint U.card g) 1 ≤ (tower (endpoint U.card g) 32)^2 := by
        unfold tower
        apply le_trans _ (Nat.le_self_pow (by decide) _)
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.pow_le_pow_right (by unfold endpoint scale;positivity) (by decide)
      exact (hU l hl').trans ((pool_mono _ _ _ h₁).trans hx)
  obtain ⟨U,_,hu,_⟩ := step (Fintype.card ι)
  have := card_le_univ U
  omega

theorem scarce (sep : separated C) (hp : primesOnly C) (hi : ∀ i, (C i).Infinite)
    (b : ℕ) (hb : 2 ≤ b) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ)
    (ht : ∀ n, ∃ w : ℤ, series C b I z n = w) (i : ι) (ha : active I z i) :
    ∀ᶠ g in atTop, (pool C (wall g) (tower (endpoint 1 g) 1) i).card ≤ amount g * amount g := by
  have he : ∀ᶠ g in atTop, ∀ U : Finset ι,
      i ∈ U → ¬Supply C U (wall g) (endpoint U.card g) (amount g) := by
    apply eventually_all.mpr
    intro U
    by_cases h : i ∈ U
    · exact (obstruction sep hp hi b hb I z ⟨i,h,ha⟩ (64^U.card) (by positivity) ht).mono
        (fun _ h' _ => h')
    simp [h]
  filter_upwards [eventually_ge_atTop 1, he] with g hg h'
  by_contra! h
  obtain ⟨U,hu,hs⟩ := retest g hg i h.le
  exact h' U hu hs

end PrimeClasses
