module

public import LambertThree.Record

@[expose] public section
noncomputable section
namespace LambertThree
open Finset PrimePairs
open scoped Classical

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {K J b : ℕ}

theorem last_bound {U : ℕ} {f : ℕ → α → ℕ} {g : ℕ → β → ℕ} {p : ℕ → γ → ℕ}
    (h : ∀ k < K, ∀ i j, (univ.image (p (g (f (k+1) i) j))).card ≤ U) :
    Fintype.card (Last K f g p) ≤ K*(Fintype.card (α × β)*U) := by
  simp only [Last,Fintype.card_sigma,Fintype.card_coe]
  apply le_trans (b:= ∑ _ : Fin K, Fintype.card (α × β)*U)
  · refine sum_le_sum fun k _ => ?_
    simpa only [card_univ,smul_eq_mul] using
      sum_le_card_nsmul univ (fun t : α × β =>
        (univ.image (p (g (f (k.val+1) t.1) t.2))).card) U
        (fun t _ => h k.val k.isLt t.1 t.2)
  simp

variable [Nonempty α] [Nonempty β] [Nonempty γ]
theorem record_budget (f : ℕ → α → ℕ) (g : ℕ → β → ℕ) (p : ℕ → γ → ℕ)
    (hf : ∀ k < K, 4^J*(univ.image (f (k+1))).card ≤ 3^J*Fintype.card α)
    (hg : ∀ k < K, ∀ i, 4^J*(univ.image (g (f (k+1) i))).card ≤ 3^J*Fintype.card β)
    (hp : ∀ k < K, ∀ i j, 4^J*(univ.image (p (g (f (k+1) i) j))).card ≤ 3^J*Fintype.card γ)
    (hj : 3*b*K^2*3^J < 4^J) :
    (b^K)^Fintype.card (Records K f g p) < 2^Fintype.card ((α × β) × γ) := by
  let X := Fintype.card α
  let Y := Fintype.card β
  let Z := Fintype.card γ
  have hd : 0 < 4^J := by positivity
  have h₁ : ∀ k < K, (univ.image (f (k+1))).card ≤ 3^J*X / 4^J :=
    fun k hk => (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm];exact hf k hk)
  have h₂ : ∀ k < K, ∀ i, (univ.image (g (f (k+1) i))).card ≤ 3^J*Y / 4^J :=
    fun k hk i => (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm];exact hg k hk i)
  have h₃ : ∀ k < K, ∀ i j, (univ.image (p (g (f (k+1) i) j))).card ≤ 3^J*Z / 4^J :=
    fun k hk i j => (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm];exact hp k hk i j)
  have hc := slots_bound h₁ h₂
  have bound : 4^J * Fintype.card (Slots K f g) ≤ 2*K*3^J*(X*Y) := by
    refine (Nat.mul_le_mul_left _ hc).trans ?_
    calc
      _ = K * (Y*((3^J*X / 4^J)*4^J)+X*((3^J*Y / 4^J)*4^J)) := by unfold X Y;ring
      _ ≤ K * (Y*(3^J*X)+X*(3^J*Y)) := Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
          (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)))
      _ = _ := by ring
  have hl : 4^J * Fintype.card (Last K f g p) ≤ K*3^J*(X*Y*Z) := by
    refine (Nat.mul_le_mul_left _ (last_bound h₃)).trans ?_
    rw [Fintype.card_prod]
    calc
      _ = K*(X*Y)*((3^J*Z/4^J)*4^J) := by unfold X Y;ring
      _ ≤ K*(X*Y)*(3^J*Z) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = _ := by ring
  have ht : 4^J * Fintype.card (Records K f g p) ≤ 3*K*3^J*(X*Y*Z) := by
    unfold Records
    rw [Fintype.card_sum,Fintype.card_prod,mul_add,← mul_assoc]
    exact (Nat.add_le_add (Nat.mul_le_mul_right Z bound) hl).trans_eq (by ring)
  have hz : 0 < X*Y*Z := Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) Fintype.card_pos
  have he : b * (K*Fintype.card (Records K f g p)) < X*Y*Z := by
    apply (Nat.mul_lt_mul_left hd).mp
    calc
      _ = b*K*(4^J * Fintype.card (Records K f g p)) := by ring
      _ ≤ b*K*(3*K*3^J*(X*Y*Z)) := Nat.mul_le_mul_left _ ht
      _ = (3*b*K^2*3^J)*(X*Y*Z) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hj hz
  rw [← pow_mul,Fintype.card_prod,Fintype.card_prod]
  exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le _).trans_lt
    (by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) he)

end LambertThree
