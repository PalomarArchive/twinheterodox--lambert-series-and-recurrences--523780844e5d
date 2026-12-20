module

public import LambertVariation.Transit
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section
namespace LambertVariation
open Finset Real Filter Walk
open scoped Classical

/-- For q=1 the changes are those of f itself. Otherwise compare the differences
    f(qn)-f(n) at n and n+h. All arguments must lie in [1,X]. -/
def moves (f : ℕ → ℤ) (q h : ℕ) (X : ℝ) :=
  (Icc 1 ⌊X⌋₊).filter fun n => (↑(q*(n+h)):ℝ) ≤ X ∧ effect f q (n+h) ≠ effect f q n

def altered (f : ℕ → ℤ) (p : ℕ) (X : ℝ) :=
  (Icc 1 ⌊X⌋₊).filter fun n => (↑(p*n):ℝ) ≤ X ∧ f (p*n) ≠ f n

def regular (f : ℕ → ℤ) (q : ℕ) (X u : ℝ) :=
  ∀ h : ℕ, 0 < h → (h:ℝ) ≤ u → u ≤ ((moves f q h X).card:ℝ)

def variationAt (f : ℕ → ℤ) (B : ℕ) (X u : ℝ) :=
  regular f 1 X u ∧ ∃ E : Finset ℕ, E.card ≤ B ∧
    ∀ p : ℕ, p.Prime → (p:ℝ) ≤ u → p ∉ E →
      u ≤ ((altered f p X).card:ℝ) ∧ regular f p X u

namespace Ladder
open Congruence
variable {L : Ladder} {i K w q p h : ℕ} {f : ℕ → ℤ} {X u : ℝ}

theorem covers (hq : q=1 ∨ q.Prime) (hh : 0 < h) :
    Changes f q h X (moves f q h X) := by
  have hp : 0 < q := hq.elim (fun e => by omega) Nat.Prime.pos
  refine ⟨hq,hh,?_⟩
  intro n hn hx he
  have hle : n ≤ q*(n+h) := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hp)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,Nat.le_floor ((Nat.cast_le.mpr hle).trans hx)⟩,hx,he⟩

theorem overlap (hp : p.Prime) :
    (moves f p 1 X).card ≤ 2*(altered f p X).card := by
  let S := altered f p X
  have hs : moves f p 1 X ⊆ S ∪ S.image (fun m => m-1) := by
    intro n hn
    obtain ⟨hn',hx,he⟩ := mem_filter.mp hn
    have h1 := mem_Icc.mp hn'
    have ht : (↑(p*n):ℝ) ≤ X :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.le_succ n))).trans hx
    by_cases h : f (p*n) = f n
    · have hne : f (p*(n+1)) ≠ f (n+1) := by
        intro ha
        exact he (by simp [effect,hp.ne_one,h,ha])
      apply mem_union_right
      refine mem_image.mpr ⟨n+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,?_⟩,hx,hne⟩,by omega⟩
      exact Nat.le_floor ((Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hp.pos)).trans hx)
    exact mem_union_left _ (mem_filter.mpr ⟨hn',ht,h⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm))

def defect (f : ℕ → ℤ) (q : ℕ) (X u : ℝ) :=
  ∃ h : ℕ, 0 < h ∧ (h:ℝ) ≤ u ∧ ((moves f q h X).card:ℝ) ≤ 2*u

theorem defect_of_shift (hu : 1 ≤ u) (ht : ¬ regular f q X u) : defect f q X u := by
  unfold regular at ht
  push Not at ht
  obtain ⟨h,hp,hh,hx⟩ := ht
  exact ⟨h,hp,hh,by linarith⟩

theorem extract (hu : 1 ≤ u) (hp : p.Prime)
    (ht : ¬ (u ≤ ((altered f p X).card:ℝ) ∧ regular f p X u)) :
    defect f p X u := by
  by_cases h : regular f p X u
  · have hh : ¬ u ≤ ((altered f p X).card:ℝ) := fun he => ht ⟨he,h⟩
    refine ⟨1,Nat.one_pos,by simpa using hu,?_⟩
    have he : ((moves f p 1 X).card:ℝ) ≤ 2*(altered f p X).card := by exact_mod_cast overlap hp
    linarith
  exact defect_of_shift hu h

theorem assemble (q : ℕ → ℕ) (hv : ∀ j ∈ Icc 1 K, (q j=1 ∨ (q j).Prime) ∧
      (q j:ℝ) ≤ exp (L.z i) ∧ Far w (q j) ∧ defect f (q j) (exp (L.total i)) (exp (L.z i)))
    (hc : ∀ j ∈ Icc 1 K, ∀ k ∈ Icc 1 K, j ≠ k → (q j).Coprime (q k)) :
    Nonempty (Faults L i K w f) := by
  choose! h ht using fun j hj => (hv j hj).2.2.2
  exact ⟨⟨q,h,fun j => moves f (q j) (h j) (exp (L.total i)),
    fun j hj => covers (hv j hj).1 (ht j hj).1,fun j hj => (hv j hj).2.1,
    fun j hj => (ht j hj).2.1,fun j hj => (ht j hj).2.2,fun j hj => (hv j hj).2.2.1,hc⟩⟩

end Ladder
end LambertVariation
