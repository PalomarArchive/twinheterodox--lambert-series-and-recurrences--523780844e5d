module

public import RareRepeats.BinaryDigits

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open RareRepeats.Path Filter

def Thin (a : ℕ → Bool) := Summable (fun i : ℕ => if a i then 1/(i:ℝ) else 0)

/-- Ringer, Prop. 9.5(i), base two, Boolean coefficients and η = 1,
together with its rational-denominator consequence. -/
def ThinObstruction :=
  ∀ a : ℕ → Bool, Thin a →
  (Rational (subsum a) → OddDen (subsum a)) ∧
  (Irrational (subsum a) → ∀ᶠ i : ℕ in atTop,
    ∀ p : ℤ, q (2*i) < |subsum a - (p:ℝ)*q i|)

namespace Expansion
variable {x : ℝ} {b c : ℕ → Bool} {h : ℕ} (v : Expansion x b h)

include v
theorem unique (u : Expansion x c h) (he : x+total q b = x+total q c) : b = c := by
  funext i
  rcases le_or_gt i h with hi|hi
  · rw [v.empty i hi,u.empty i hi]
  rw [←v.digit_eq i hi,←u.digit_eq i hi,he]

theorem sparse {L : ℕ → Prop} (hr : Rare b) (hl : ∀ i, b i = true → L i) :
    SparseDigits L (x+total q b) := by
  refine ⟨?_,h,fun i hi hv => hl i (by rwa [v.digit_eq i hi] at hv)⟩
  obtain ⟨C,hC⟩ := hr
  refine ⟨h+C,fun X => ?_⟩
  have he : (Ioc 0 X).filter (fun i => oneAt (x+total q b) i = true) ⊆
      Ioc 0 h ∪ (Ioc 0 X).filter (fun i => b i = true) := by
    intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    rcases le_or_gt i h with ih|ih
    · exact mem_union_left _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,ih⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,by rwa [v.digit_eq i ih] at hu⟩)
  refine ((card_le_card he).trans (card_union_le _ _)).trans ?_
  rw [add_mul,Nat.card_Ioc,Nat.sub_zero]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (hC X)

theorem mass (ho : ThinObstruction) {a : ℕ → Bool} (ha : subsum a = x + total q b)
    (hi : Irrational (subsum a)) : ¬Thin a := by
  intro ht
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((ho a ht).2 hi)
  obtain ⟨i,hi,_,hg⟩ := v.gap 2 (n+h)
  obtain ⟨z,hz⟩ := v.stage i (by omega)
  have he : (z:ℝ)*q i = x+tab q b i := by
    push_cast at hz
    rw [←hz,qi]
    field_simp
  have hu := hn i (by omega) z
  rw [ha,he,add_sub_add_left_eq_sub,abs_of_pos (v.error i).1] at hu
  have hl := (v.error (2*i)).2
  rw [tab_stable (by omega : i ≤ 2*i) hg] at hl
  exact hu.not_ge hl.le
end Expansion
end RareRepeats
