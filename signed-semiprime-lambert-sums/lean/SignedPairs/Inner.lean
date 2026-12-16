module

public import SignedPairs.Frames
public import PrimeWords.ArrayData

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords

def width (g : ℕ) := (8*g+1)*64^g

theorem width_pos (g : ℕ) : 0 < width g := by unfold width; positivity

theorem narrow (g H : ℕ) :
    ∃ r : Axis (12^g) (4*g) H, ∀ k ≤ 4*g, ∀ i, r.proj k i < width g := by
  obtain ⟨I,h,⟨f⟩⟩ := Frame.exists_frame g
  let r := (Fintype.equivFinOfCardEq f.count).symm
  let C : ℤ := 4*g*64^g
  have hc (i) : f.v i ≤ C :=
    (f.size i).2.2.2.1.trans
      (mul_le_mul_of_nonneg_left (f.size i).2.1.le (by positivity))
  let U := fun i => (f.u (r i)).toNat
  let V := fun i => (C-f.v (r i)).toNat
  have hu (i) : (U i:ℤ) = f.u (r i) := Int.toNat_of_nonneg (f.size _).1
  have hv (i) : (V i:ℤ) = C-f.v (r i) := Int.toNat_of_nonneg (sub_nonneg.mpr (hc _))
  have ht (k : ℕ) i : ((V i + k*U i:ℕ) : ℤ) = C + (k*f.u (r i) - f.v (r i)) := by
    push_cast; rw [hu,hv]; ring
  have hl (k : ℕ) (hk : 4*g < k) (i j : I) (hij : f.u i < f.u j) :
      (k:ℤ)*f.u i - f.v i < k*f.u j - f.v j := by
    have hh : 4*(g:ℤ) < k := by exact_mod_cast hk
    linarith only [f.limit i j hij,mul_lt_mul_of_pos_right hh (sub_pos.mpr hij)]
  refine ⟨⟨U,V,fun i => f.ε (r i),r.symm f.c,?_,
    fun i => (f.size _).2.2.2.2,?_,?_,?_,?_⟩,?_⟩
  · intro i j he
    apply r.injective
    apply f.distinct
    rw [← hu,← hu,he]
  · simp [U,f.zero.1,f.zero.2.2]
  · intro i
    apply Nat.cast_le (α:=ℤ) |>.mp
    rw [ht,hv,r.apply_symm_apply,f.zero.2.1]
    push_cast
    linarith only [(f.size (r i)).2.2.2.1]
  · intro k hk hh F
    have he := f.crush k (by omega) (by omega) (fun z => F (C+z).toNat)
    rw [← r.sum_comp (fun i => f.ε i * F (C+((k:ℤ)*f.u i-f.v i)).toNat)] at he
    convert he using 1
    apply sum_congr rfl
    intro i _
    rw [← ht,Int.toNat_natCast]
  · intro k hk _ i j he
    have he' := congrArg (fun n : ℕ => (n:ℤ)) he
    dsimp only at he'
    rw [ht,ht] at he'
    apply r.injective
    apply f.distinct
    rcases lt_trichotomy (f.u (r i)) (f.u (r j)) with hh|hh|hh
    · linarith [hl k hk _ _ hh]
    · exact hh
    linarith [hl k hk _ _ hh]
  intro k hk i
  change V i + k * U i < width g
  apply Nat.cast_lt (α:=ℤ) |>.mp
  rw [ht]
  unfold width C
  push_cast
  have hz : (k:ℤ) ≤ 4*g := by omega
  have hm := mul_le_mul hz (f.size (r i)).2.1.le (f.size _).1 (by positivity)
  linarith only [hm,(f.size (r i)).2.2.1,show (0:ℤ) < 64^g by positivity]

end SignedPairs
