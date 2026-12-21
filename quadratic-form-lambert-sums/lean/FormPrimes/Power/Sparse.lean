module

public import FormPrimes.Power.Quantities

@[expose] public section
noncomputable section
namespace PowerClasses
open Filter Finset Real
open scoped Classical

def hits (P : ℕ → Prop) (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter P

def Sparse (P : ℕ → Prop) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ᶠ X : ℝ in atTop, ((hits P X).card:ℝ) ≤ X^α

variable {P Q : ℕ → Prop} {j n : ℕ} {X : ℝ}

theorem mem_hits : n ∈ hits P X ↔ 0 < n ∧ (n:ℝ) ≤ X ∧ P n := by
  simp only [hits,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1.1,(Nat.le_floor_iff' (Nat.ne_of_gt h.1.1)).mp h.1.2,h.2⟩,
    fun h => ⟨⟨h.1,Nat.le_floor h.2.1⟩,h.2.2⟩⟩

theorem Sparse.sub (h : Sparse P) (h' : ∀ n, 0 < n → Q n → P n) : Sparse Q := by
  intro α ha
  filter_upwards [h α ha] with x hx
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hx
  intro n hn
  obtain ⟨hp,hl,hq⟩ := mem_hits.mp hn
  exact mem_hits.mpr ⟨hp,hl,h' n hp hq⟩

theorem Sparse.none (h : ∀ n, 0 < n → ¬ P n) : Sparse P := by
  intro α _
  filter_upwards [eventually_gt_atTop 0] with X hx
  have hh : hits P X = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn =>
    h n (mem_hits.mp hn).1 (mem_hits.mp hn).2.2
  rw [hh,card_empty,Nat.cast_zero]
  positivity

theorem Sparse.add (h : Sparse P) (hq : Sparse Q) : Sparse (fun n => P n ∨ Q n) := by
  intro α ha
  have hh : 0 < α / 2 := by positivity
  filter_upwards [h _ hh,hq _ hh,(tendsto_rpow_atTop hh).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with x hp hx ht hu
  have h1 : hits (fun n => P n ∨ Q n) x ⊆ hits P x ∪ hits Q x := by
    intro n hn
    rw [mem_hits] at hn
    rw [mem_union,mem_hits,mem_hits]
    tauto
  refine (Nat.cast_le.mpr ((card_le_card h1).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  have he : x^(α/2) * x^(α/2) = x^α := by rw [← Real.rpow_add hu,add_halves]
  nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ x^(α/2))]

theorem Sparse.union {ι : Type} {s : Finset ι} {T : ι → ℕ → Prop}
    (h : ∀ i ∈ s, Sparse (T i)) : Sparse (fun n => ∃ i ∈ s, T i n) := by
  induction s using Finset.induction_on with
  | empty => exact Sparse.none (by simp)
  | @insert i s _ ih =>
    have hs := (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
    exact hs.sub (by simp)

theorem Sparse.dilate (h : Sparse P) (j : ℕ) :
    Sparse (fun n => j ∣ n ∧ P (n/j)) := by
  intro α ha
  filter_upwards [h α ha] with x hx
  refine (Nat.cast_le.mpr (card_le_card_of_injOn (fun n => n/j) ?_ ?_)).trans hx
  · intro n hn
    obtain ⟨hp,hl,hd,ht⟩ := mem_hits.mp hn
    exact mem_hits.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) (Nat.pos_of_dvd_of_pos hd hp),
      (Nat.cast_le.mpr (Nat.div_le_self ..)).trans hl,ht⟩
  · intro n hn m hm he
    simpa only [Nat.div_mul_cancel (mem_hits.mp hn).2.2.1,
      Nat.div_mul_cancel (mem_hits.mp hm).2.2.1] using congrArg (· * j) (show n/j=m/j from he)

theorem Sparse.atPower (h : Sparse P) {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ((hits P (Z^C)).card:ℝ) ≤ Z^ε := by
  filter_upwards [(tendsto_rpow_atTop hc).eventually (h (ε/C) (by positivity)),
    eventually_gt_atTop 0] with z hz hp
  rwa [← Real.rpow_mul hp.le,mul_div_cancel₀ _ hc.ne'] at hz

end PowerClasses
