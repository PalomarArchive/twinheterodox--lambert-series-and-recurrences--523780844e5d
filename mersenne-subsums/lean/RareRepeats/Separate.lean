module

public import RareRepeats.CountColumn

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh
variable {f : ℕ → ℕ} {N k m H Y V J j : ℕ} {e : Bool} {α : ℝ} {P : Finset ℕ}

def signal (P : Finset ℕ) (Y : ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ p ∈ P, (f ((Y+4)/p):ℝ)

theorem Setup.separate (u : Setup N H Y V P) (s : Pick H P Y V J) (h : Failed N k m e α f)
    (hm : m < Y) (hj : j ∈ Icc 1 H) :
    let z := if j = 4 then signal P Y f else 0
    z ≤ (column f 1 m (Y+j):ℝ) ∧ (column f 1 m (Y+j):ℝ) ≤ z + plain H j := by
  intro z
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  let D := (Ioc 1 H).filter (· ∣ j)
  let B := if j = 4 then P else ∅
  let v (a : ℕ) := (f ((Y+j)/a):ℝ)
  have hy : 0 < Y+j := by omega
  have hB : ∀ p ∈ B, j = 4 ∧ p ∈ P := by
    intro p hp
    by_cases e4 : j = 4 <;> simp_all only [B,↓reduceIte,notMem_empty,true_and]
  have hd : Disjoint D B := by
    refine disjoint_left.mpr fun p h1 h2 => ?_
    have := s.large p (hB p h2).2
    have := (mem_Ioc.mp (mem_filter.mp h1).1).2
    omega
  have hall : D ∪ B ⊆ (Y+j).divisors := by
    intro a ha
    refine Nat.mem_divisors.mpr ⟨?_,hy.ne'⟩
    rcases mem_union.mp ha with h1|h1
    · obtain ⟨ha',ha''⟩ := mem_filter.mp h1
      obtain ⟨al,ah⟩ := mem_Ioc.mp ha'
      have haf : a ∣ F H := Nat.dvd_factorial (by omega) (by omega)
      exact dvd_add (haf.trans ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans s.low)) ha''
    obtain ⟨rfl,h2⟩ := hB a h1
    exact s.factor h2
  have heq : (column f 1 m (Y+j):ℝ) = (∑ a ∈ D, v a) + z := by
    have hz : z = ∑ a ∈ B, v a := by
      by_cases he : j = 4 <;> simp [he,z,B,v,signal]
    rw [hz,← sum_union hd,h.by_divisor hy]
    symm
    apply sum_subset hall
    intro a ha hn
    have h0 : f ((Y+j)/a) = 0 := by
      by_contra hw
      apply hn
      rcases u.active s h hm (mem_Icc.mpr ⟨hj1,hj2⟩) (Nat.dvd_of_mem_divisors ha) hw with ad|⟨e4,ap⟩
      · exact mem_union_left _ ad
      exact mem_union_right _ (by simp [B,e4,ap])
    simp [v,h0]
  have hr : (∑ a ∈ D, v a) ≤ plain H j := by
    unfold plain
    rw [← sum_filter]
    apply sum_le_sum
    intro a ha
    have ah := (mem_Ioc.mp (mem_filter.mp ha).1).2
    have hw := h.window
    unfold Window at hw
    have hlt : a*k < Y+j :=
      lt_of_le_of_lt (Nat.mul_le_mul ah (show k ≤ 2*N by omega)) (by have := u.high; omega)
    have hne : (Y+j)/a ≠ k := by
      intro eq
      have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (hall (mem_union_left _ ha)))
      rw [eq] at this
      omega
    unfold v
    exact_mod_cast h.small _ hne
  rw [heq,add_comm]
  exact ⟨le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _),add_le_add le_rfl hr⟩

end Trial
end RareRepeats
