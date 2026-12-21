module

public import RareRepeats.Parity

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

variable {a : ℕ → Bool} {h : ℕ} {r : ℝ}

theorem thin_of_gaps {N : ℕ} (hn : 0 < N)
    (hg : ∀ i j, N ≤ i → i < j → a i = true → a j = true → 3*i ≤ 2*j) : Thin a := by
  let f (i : ℕ) := if a (i+N) then 1/((i+N:ℕ):ℝ) else 0
  have hu (s : Finset ℕ) : ∀ t : ℝ, 0 < t →
      (∀ j ∈ s, a (j+N) = true → t ≤ (↑(j+N:ℕ) : ℝ)) → ∑ i ∈ s, f i ≤ 3/t := by
    induction s using Finset.induction_on_min with
    | empty => intro t ht _;rw [sum_empty];positivity
    | insert i s hi ih =>
      intro t ht hs
      rw [sum_insert (show i ∉ s by intro h;exact (hi i h).false)]
      by_cases ha : a (i+N) = true
      · have hb := hs i (mem_insert_self _ _) ha
        have hh := ih (3*t/2) (by positivity) (by
          intro j hj hm
          have hz : 3*(↑(i+N:ℕ) : ℝ) ≤ 2*(↑(j+N:ℕ) : ℝ) := by
            exact_mod_cast hg _ _ (Nat.le_add_left _ _) (Nat.add_lt_add_right (hi j hj) _) ha hm
          linarith)
        rw [show f i = 1/((i+N:ℕ):ℝ) by simp [f,ha]]
        refine (add_le_add (one_div_le_one_div_of_le ht hb) hh).trans ?_
        field_simp
        norm_num
      rw [show f i = 0 by simp [f,ha],zero_add]
      exact ih t ht fun j hj => hs j (mem_insert_of_mem hj)
  apply (summable_nat_add_iff N).mp
  change Summable f
  refine summable_of_sum_le (c:=3/1) (fun i => ?_) (fun s => hu s 1 (by norm_num) ?_)
  · change 0 ≤ f i
    unfold f;split <;> positivity
  · intro j _ _
    exact_mod_cast (show 1 ≤ j+N by omega)

theorem change_window (ha : Stays a h r) (hw : Irrational W) (hr : EvenDen r)
    (ho : ThinObstruction) (T : ℕ) :
    ∃ i ≥ T, a i = false ∧ a (i+1) = true ∧
      ∃ j, i+1 < j ∧ j ≤ 2*i-2 ∧ a j = true := by
  obtain ⟨m,hm,hz⟩ := ha.omitted hw hr.1 (T+12)
  have hu := (hr.add (odd_prefix a h)).mass ho ha.eq
  by_contra! hh
  have hv (i : ℕ) (hi : m+1 ≤ i) : a (i+1) = true → a i = false := by
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hz
    | succ i hi ih =>
      intro h1
      by_contra! h2
      have h3 : a (i+1) = true := by simpa using h2
      have h4 := hh i (by omega) (ih h3) h3 (i+2) (by omega) (by omega)
      simp [h1] at h4
  apply hu
  apply thin_of_gaps (N:=m+2) (by omega)
  intro i j hi hj hp hq
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  by_contra! hx
  have h4 := hh i (by omega) (hv i (by omega) hp) hp j hj (by omega)
  simp [hq] at h4

end RareRepeats
