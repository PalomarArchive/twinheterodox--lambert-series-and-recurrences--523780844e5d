module
public import MersenneShifts.Alternating
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {j L M C T r a b m R : ℕ} {u v : Word} {S V : Finset ℕ}

def Hit (S : Finset ℕ) (m R l : ℕ) :=
  ∃ i ∈ S, ∃ h, l ≤ h ∧ m ≤ h*i ∧ h*i ≤ m+R

/-- Finite comparison of the continuations. Beyond the waiting period
only positions of V can be transitions in the difference word. -/
structure Frame (u v : Word) (S V : Finset ℕ) (j L C M T : ℕ) : Prop where
  scale : Scale j L C M
  size : j ≤ T
  room : 10*T ≤ L
  bound : ∀ y, j ≤ y → y ≤ 5*T → |carry u v j L y| ≤ 2^M
  first : ∀ i ∈ S, j ≤ i
  changes : ∀ i, j ≤ i → i ≤ 5*T → i ∉ S → plain (u i) ∧ plain (v i)
  forbid : ∀ i ∈ S, ∀ h : ℕ, 1 ≤ h → h*i ≤ L → h*i ∈ V
  breaks : ∀ i, 2*j ≤ i → i < 5*T → i ∉ V → diff u v (i+1) = diff u v i
  price : V.card ≤ M^3

theorem Frame.constant (h : Frame u v S V j L C M T)
    (ha : 2*j ≤ a) (hb : b ≤ 5*T)
    (hav : ∀ i, a ≤ i → i ≤ b → i ∉ V) (hm : a ≤ m) (hm' : m ≤ b) :
    diff u v m = diff u v a := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact (h.breaks n (by omega) (by omega) (hav n hn (by omega))).trans (ih (by omega))

theorem clear_window (V : Finset ℕ) (m b : ℕ) :
    ∃ a, m ≤ a ∧ a ≤ m + V.card*(b+1) ∧ ∀ y, 2*a ≤ y → y ≤ 2*a+b → y ∉ V := by
  by_contra! h
  have hf (i : range (V.card+1)) : ∃ y : V, 2*(m+i.val*(b+1)) ≤ y.val ∧
      y.val ≤ 2*(m+i.val*(b+1))+b := by
    obtain ⟨y,h1,h2,h3⟩ := h _ (Nat.le_add_right m (i.val*(b+1)))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp i.property))) _)
    exact ⟨⟨y,h3⟩,h1,h2⟩
  choose f hf' using hf
  have hinj : Function.Injective f := by
    have hl (i k : range (V.card+1)) (he : f i = f k) : ¬ i.val < k.val := by
      intro hle
      have := Nat.mul_le_mul_right (b+1) hle
      rw [Nat.succ_mul i.val] at this
      have h1 := hf' i
      rw [he] at h1
      have h2 := hf' k
      omega
    intro i k he
    exact Subtype.ext (le_antisymm (not_lt.mp (hl k i he.symm)) (not_lt.mp (hl i k he)))
  have := Fintype.card_le_of_injective f hinj
  simp at this

def Trace (u v : Word) (S : Finset ℕ) (j T r R : ℕ) :=
  ∀ m, j ≤ m → m ≤ 2*T → 4*m ≤ r*j → diff u v m ≠ 0 → Hit S m R 2

/-- A proper source at y comes either from a changed position or
from an earlier selection difference covered by the induction. -/
theorem Frame.lift (h : Frame u v S V j L C M T) (ht : Trace u v S j T r R)
    {i y k : ℕ} (hi : j ≤ i) (hi' : i ≤ 2*T) (hr : 4*i ≤ r*j)
    (he : u i ≠ v i) (hy : y = k*i) (hy' : y ≤ L) (_hk : 1 ≤ k) : Hit S y (C*R) k := by
  have hp : 0 < j := by
    obtain ⟨_,_,hh,hp⟩ := h.scale.basic
    exact lt_of_lt_of_le (by positivity) hh
  have hk' : k ≤ C := by
    apply Nat.le_of_mul_le_mul_right _ hp
    exact (Nat.mul_le_mul_left k hi).trans (hy.symm.trans_le (hy'.trans h.scale.size.le))
  by_cases hs : i ∈ S
  · exact ⟨i,hs,k,le_rfl,hy.le,hy.symm.le.trans (Nat.le_add_right _ _)⟩
  obtain ⟨hu,hv⟩ := h.changes i hi (by omega) hs
  have hg : diff u v i ≠ 0 := fun e => he (recover hu hv (sub_eq_zero.mp e))
  obtain ⟨d,hd,p,hp,hl,hu⟩ := ht _ hi hi' hr hg
  refine ⟨d,hd,k*p,Nat.le_mul_of_pos_right _ (by omega),?_,?_⟩
  · rw [mul_assoc,hy]; exact Nat.mul_le_mul_left k hl
  · rw [mul_assoc,hy]
    have := Nat.mul_le_mul_left k hu
    rw [mul_add] at this
    exact this.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk') _)

end MersenneShifts.Stages.Binary
