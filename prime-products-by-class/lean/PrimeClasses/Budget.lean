module

public import PrimeClasses.Sample

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open PrimeProducts (tower budget tower_step cost_sample samplingBound)

variable {V D R s : ℕ}

theorem small_fact (hv : 4 ≤ V) (hd : D ≤ V) : D.factorial ≤ tower V 2 := by
  calc
    _ ≤ D^D := Nat.factorial_le_pow _
    _ ≤ (tower V 1)^V := by
      have := (budget V 1 hv (by decide)).1
      gcongr <;> omega
    _ = _ := (budget V 1 hv (by decide)).2.1

theorem cost_start {α : Type} {S : Finset α} {r : α → ℕ}
    (hv : 4 ≤ V) (hd : D ≤ V) (hs : S.card ≤ V)
    (hR : R ≤ tower V 2) (hr : ∀ i ∈ S, r i ≤ tower V 2) :
    2*(D.factorial * (∏ i ∈ S, r i) * R) + D.factorial*D ≤ tower V 8 := by
  have hf := small_fact hv hd
  have h₁ : (∏ i ∈ S, r i) ≤ tower V 3 := by
    calc
      _ ≤ ∏ _i ∈ S, tower V 2 := prod_le_prod hr
      _ ≤ _ := by
        rw [prod_const]
        exact (Nat.pow_le_pow_right (by unfold tower;positivity) hs).trans_eq (budget V 2 hv (by decide)).2.1
  have h₂ := (Nat.mul_le_mul (hf.trans (tower_step V 2 3 hv (by decide))) h₁).trans
    (budget V 3 hv (by decide)).2.2.1
  have h₃ := (Nat.mul_le_mul h₂ (hR.trans (tower_step V 2 4 hv (by decide)))).trans
    (budget V 4 hv (by decide)).2.2.1
  change _ ≤ tower V 5 at h₃
  have h₄ := (Nat.mul_le_mul hf (hd.trans (budget V 2 hv (by decide)).1)).trans
    ((budget V 2 hv (by decide)).2.2.1.trans (tower_step V 3 5 hv (by decide)))
  exact le_trans (by omega : _ ≤ 4*tower V 5)
    ((budget V 5 hv (by decide)).2.2.2.trans (tower_step V 6 8 hv (by decide)))

theorem cost_end {α : Type} {S : Finset α} {q : α → ℕ}
    (hv : 4 ≤ V) (hd : D ≤ V) (hs : S.card ≤ V)
    (hR : R ≤ tower V 2) (hq : ∀ i ∈ S, q i ≤ tower V 10) :
    2*tower V 10 + 2*((∏ i ∈ S, (q i)^2)*R*D.factorial) ≤ tower V 32 := by
  refine le_trans ?_ (cost_sample V S.card V hv hs le_rfl)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [mul_assoc,samplingBound]
  apply Nat.mul_le_mul
  · rw [← prod_const]
    exact prod_le_prod fun i hi => Nat.pow_le_pow_left (hq i hi) _
  have h := (Nat.mul_le_mul hR (small_fact hv hd)).trans (budget V 2 hv (by decide)).2.2.1
  apply (h.trans (tower_step V 3 10 hv (by decide))).trans
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_self_pow (by omega) _)

theorem cost_mean {e L : ℕ} (hv : 4 ≤ V) (hs : s ≤ V^2)
    (he : e ≤ 32) (hl : V^36 ≤ 2^L) : 2*(s * (2*(V^e+2))) ≤ 2^L := by
  have hh : 16 ≤ V^2 := by nlinarith
  have h₂ := Nat.pow_le_pow_right (by omega : 0 < V) he
  have h₃ := Nat.pow_le_pow_right (by omega : 0 < V) (by decide : 2 ≤ 32)
  apply le_trans _ hl
  rw [show 36 = 2+(2+32) by decide,pow_add,pow_add,mul_left_comm 2 s]
  exact Nat.mul_le_mul hs (by nlinarith)

end PrimeClasses
