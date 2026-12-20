module
public import FixedShifts.Growth

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset Filter PrimeWords.Screen

structure Block (k i W U : ℕ) : Prop extends Popular k W U where
  low : (radius k i)^4 ≤ U
  high : U < limit k i
  mult : W ∣ U
  rough : ∀ x < size k, ∀ p : ℕ, p.Prime → p ∣ U+x → 2*size k < p → cut k i < p

variable {k i W U r : ℕ}

theorem Block.positive (b : Block k i W U) : 0 < U :=
  lt_of_lt_of_le (by unfold radius; positivity) b.low

def capacity (k i r : ℕ) :=
  denom (size k) ≤ i ∧ i < cut k i ∧
    ∀ W ≤ i, ∀ A : Finset ℕ, #A ≤ (i+1)^(2*r+10) →
      factor (size k) #A * (4*W*2^loss (size k) (height k i+1)) < cut k i

theorem sieve (hk : 2000 ≤ k) (hc : capacity k i r) (mw : Modulus (size k) W)
    (hw : W ≤ i) (A : Finset ℕ) (ha : #A ≤ (i+1)^(2*r+10)) :
    ∃ U, Block k i W U ∧ Safe (cut k i) (size k) U A := by
  let X := radius k i
  let h := height k i+1
  have hi := hc.1
  have hq : 0 < cut k i := by have := cut_two k i; omega
  have hqx := cut_le hi
  have hqn := hqx.trans (radius_limit k i)
  have hs : size k ≤ i := by unfold denom at hi; omega
  have hwx := hw.trans (hc.2.1.le.trans hqx)
  obtain ⟨D,hd,hn,he⟩ := many (L:=8*k) (size_pos _) le_rfl (radius_lo hi)
    (radius_hi k i) (grid k) mw hwx
  have hu (u : ℕ) (hu' : u ∈ D) : u < limit k i := mem_range.mp (mem_filter.mp (hd hu')).1
  rw [mul_right_comm 4 #D W,mul_right_comm _ #D] at hn
  obtain ⟨u,hm,hf⟩ := safe_choice hq hqn (hs.trans (hc.2.1.le.trans hqn))
    (hc.2.2 W hw A ha) hn hu
  have H := hd hm
  refine ⟨u,⟨popular hk (he u hm).2,(he u hm).1,hu _ hm,
    Nat.modEq_zero_iff_dvd.mp (mem_filter.mp H).2.1,?_⟩,hf⟩
  intro x hx p hp hp' hp2
  have hnw : ¬p ∣ W := fun hv => hp2.not_ge (mw.smooth _ hp hv)
  have hpos := (show 0 < X^4 by unfold X radius; positivity).trans_le (he u hm).1
  have ho : p ∈ outside W (u+x) := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hp',by omega⟩,hnw⟩
  exact (cutoff H (show 0 < 1 by decide) (by simpa [group] using hx : x ∈ group k 1)
    ho (size_pos _)).resolve_left (by simpa using hp2.not_ge)

theorem slow (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ i in atTop, P k i) :
    ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧ (∀ i, f i ≤ i) ∧
      ∀ᶠ i in atTop, P (f i) i := by
  classical
  let ok := fun i k => ∀ j ≥ i, P k j
  let f := fun i => Nat.findGreatest (ok i) i
  have hm : Monotone f := by
    intro i j hij
    exact (Nat.findGreatest_mono_right (ok i) hij).trans
      (Nat.findGreatest_mono_left (Q:=ok j) (fun _ ha l hl => ha l (hij.trans hl)) _)
  have ht : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h k)
    filter_upwards [eventually_ge_atTop n,eventually_ge_atTop k] with i hi hk
    exact Nat.le_findGreatest (P:=ok i) hk (fun j hj => hn j (hi.trans hj))
  refine ⟨f,hm,ht,fun i => Nat.findGreatest_le _,?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  exact Nat.findGreatest_of_ne_zero (P:=ok i) (n:=i) rfl hi.ne' i le_rfl

theorem allowance_exists :
    ∃ R : ℕ → ℕ, Monotone R ∧ Tendsto R atTop atTop ∧ (∀ i, R i ≤ i) ∧
      ∀ᶠ i in atTop, ∀ k ≤ R i, capacity k i (R i) := by
  refine slow (fun r i => ∀ k ≤ r, capacity k i r) ?_
  intro r
  have ha : ∀ᶠ i in atTop, ∀ k ∈ Iic r, capacity k i r :=
    (eventually_all_finset _).mpr (fun k _ => abundant k (2*r+10) (by omega))
  simpa using ha

end FixedShifts.Screen
