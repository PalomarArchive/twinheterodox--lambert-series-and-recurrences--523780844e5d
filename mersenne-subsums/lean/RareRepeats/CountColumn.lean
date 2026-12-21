module

public import RareRepeats.Reading

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh
variable {f : ℕ → ℕ} {N k m H Y V J j a : ℕ} {e : Bool} {α : ℝ} {P : Finset ℕ}

theorem Failed.by_divisor (h : Failed N k m e α f) {y : ℕ} (hy : 0 < y) :
    (column f 1 m y:ℝ) = ∑ a ∈ y.divisors, (f (y/a):ℝ) := by
  rw [Nat.sum_div_divisors y (fun i => (f i:ℝ))]
  unfold column
  push_cast
  rw [← sum_filter]
  apply sum_subset
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,hy.ne'⟩
  intro i hi hn
  have hd := Nat.dvd_of_mem_divisors hi
  have hp := Nat.pos_of_dvd_of_pos hd hy
  have hu : m < i := by
    by_contra! he
    exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,he⟩,hd⟩)
  simp [h.high i hu]

theorem Failed.col_cap (h : Failed N k m e α f) {y : ℕ} (hy : 0 < y) :
    0 ≤ (column f 1 m y:ℝ) ∧ (column f 1 m y:ℝ) ≤ 2*y.divisors.card := by
  rw [h.by_divisor hy]
  refine ⟨sum_nonneg fun i _ => Nat.cast_nonneg _,?_⟩
  exact (sum_le_card_nsmul _ _ 2 (fun i _ => by exact_mod_cast h.cap (y/i))).trans
    (by simp [mul_comm])

structure Setup (N H Y V : ℕ) (P : Finset ℕ) : Prop where
  high : H*(2*N) < Y
  small : Y+H ≤ N*V
  fit : ∀ p ∈ P, Y+4 < p*(2*N)

theorem Setup.active (u : Setup N H Y V P) (s : Pick H P Y V J) (h : Failed N k m e α f)
    (hm : m < Y) (hj : j ∈ Icc 1 H) (ha : a ∣ Y+j) (hz : f ((Y+j)/a) ≠ 0) :
    a ∈ (Ioc 1 H).filter (· ∣ j) ∨ (j = 4 ∧ a ∈ P) := by
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  have hy : 0 < Y+j := by omega
  have eq := Nat.mul_div_cancel' ha
  have h1 : 1 < a := by
    have hp := Nat.pos_of_dvd_of_pos ha hy
    by_contra! he
    rw [show a = 1 by omega,Nat.div_one] at hz
    exact hz (h.high _ (by omega))
  have hl : N < (Y+j)/a := by
    by_contra! he
    exact hz (h.low _ he)
  have hv : a ≤ V := by
    have hh := Nat.mul_lt_mul_of_pos_left hl (show 0 < a by omega)
    rw [eq,mul_comm a N] at hh
    have : N*a < N*V := by have := u.small; omega
    exact (Nat.lt_of_mul_lt_mul_left this).le
  rcases s.forced j (mem_Icc.mpr ⟨hj1,hj2⟩) a hv ha with d | ⟨rfl,p,hp,hd⟩
  · exact Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,(Nat.le_of_dvd hj1 d).trans hj2⟩,d⟩)
  right
  refine ⟨rfl,?_⟩
  obtain ⟨r,rfl⟩ := hd
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro he; simp [he] at h1)
  have hr1 : r = 1 := by
    by_contra hn
    have hge := Nat.mul_le_mul_left p
      (Nat.mul_le_mul (show 2 ≤ r by omega) hl.le)
    rw [← mul_assoc p r,eq] at hge
    exact (u.fit p hp).not_ge hge
  simpa [hr1] using hp

end Trial
end RareRepeats
