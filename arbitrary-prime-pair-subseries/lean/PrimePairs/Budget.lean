module

public import PrimePairs.Outer

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
variable {K J b H A B W : ℕ}

theorem slot_budget (f : ℕ → α → ℕ) (g : ℕ → β → ℕ)
    (hf : ∀ k < K, 4^J*(univ.image (f (k+1))).card ≤ 3^J*Fintype.card α)
    (hg : ∀ k < K, ∀ i, 4^J*(univ.image (g (f (k+1) i))).card ≤ 3^J*Fintype.card β)
    (hj : 2*b*K^2*3^J < 4^J) :
    (b^K)^Fintype.card (Slots K f g) < 2^Fintype.card (α × β) := by
  let X := Fintype.card α
  let Y := Fintype.card β
  have hd : 0 < 4^J := by positivity
  have h₁ : ∀ k < K, (univ.image (f (k+1))).card ≤ 3^J*X / 4^J :=
    fun k hk => (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm];exact hf k hk)
  have h₂ : ∀ k < K, ∀ i, (univ.image (g (f (k+1) i))).card ≤ 3^J*Y / 4^J :=
    fun k hk i => (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm];exact hg k hk i)
  have hc := slots_bound h₁ h₂
  have bound : 4^J * Fintype.card (Slots K f g) ≤ 2*K*3^J*(X*Y) := by
    refine (Nat.mul_le_mul_left _ hc).trans ?_
    calc
      _ = K * (Y*((3^J*X / 4^J)*4^J)+X*((3^J*Y / 4^J)*4^J)) := by unfold X Y;ring
      _ ≤ K * (Y*(3^J*X)+X*(3^J*Y)) := Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
          (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)))
      _ = _ := by ring
  have hxy : 0 < X*Y := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have he : b * (K*Fintype.card (Slots K f g)) < X*Y := by
    apply (Nat.mul_lt_mul_left hd).mp
    calc
      _ = b*K*(4^J * Fintype.card (Slots K f g)) := by ring
      _ ≤ b*K*(2*K*3^J*(X*Y)) := Nat.mul_le_mul_left _ bound
      _ = (2*b*K^2*3^J)*(X*Y) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hj hxy
  rw [← pow_mul,Fintype.card_prod]
  exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le _).trans_lt
    (by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) he)

theorem records (hk : K < H) (hj : 2*b*K^2*3^J < 4^J) (hB : (H+1)^(K*J) ≤ B)
    (A W : ℕ) :
    (b^K)^Fintype.card (Slots K ((Inner.lines K J H).shift A)
      ((Outer.lines K J H A B).shift W)) <
      2^Fintype.card (Rows K J Bool × Rows K J (Fin (4*B))) := by
  have hpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  have : NeZero (4*B) := ⟨by positivity⟩
  apply slot_budget _ _ _ _ hj
  · exact fun _ he => Inner.early he A
  intro k he i
  exact Outer.early he ((Inner.bound hk (k:=k+1) (by omega) i).le.trans hB) H A W

end PrimePairs
