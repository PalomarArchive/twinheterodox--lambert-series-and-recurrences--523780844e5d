module

public import LambertDigits.Density
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem all_blocks (b : ℕ) (D : Set ℕ) (hb : 2 ≤ b) (hd : Sparse D)
    (h m : ℕ) (hm : m < b^h) :
    0 < probability b (selection D) h m ∧
    Tendsto (positions b h m (value b (selection D))) atTop
      (nhds (probability b (selection D) h m)) := by
  refine ⟨?_,block_limit b _ hb hd.2.2.2 (sparse_irrational b D hb hd) h m hm⟩
  obtain ⟨y,hu,hv⟩ := exists_between (word_bounds b h m hb hm).2.1
  exact positive_arc b (selection D) _ _ y (by rw [full_support b D hb hd];exact Set.mem_univ _)
    ⟨hu,hv⟩

def squares : Set ℕ := (fun p : ℕ => p^2) '' {p | Nat.Prime p}

theorem sparse_squares : Sparse squares := by
  have hinj := Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0)
  refine ⟨Nat.infinite_setOfPred_prime.image hinj.injOn,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    have := Nat.Prime.two_le hp
    nlinarith
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hne
    exact ((Nat.coprime_primes hp hq).mpr (by rintro rfl;exact hne rfl)).pow _ _
  · apply (hinj.summable_iff (f := weight (selection squares)) ?_).mp
    · apply Summable.of_nonneg_of_le _ _ (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
      · intro p
        simp only [Function.comp_apply,weight]
        positivity
      · intro p
        simp only [Function.comp_apply,weight,Nat.cast_pow]
        apply div_le_div_of_nonneg_right _ (by positivity)
        unfold selection
        split <;> norm_num
    · intro d hd
      have hn : d ∉ squares := fun ⟨p,_,hp⟩ => hd ⟨p,hp⟩
      simp [weight,selection,hn]

theorem prime_blocks (h m : ℕ) (hm : m < 2^h) :
    0 < probability 2 (selection squares) h m ∧
    Tendsto (positions 2 h m (value 2 (selection squares))) atTop
      (nhds (probability 2 (selection squares) h m)) := by
  exact all_blocks 2 squares le_rfl sparse_squares h m hm

end LambertDigits
