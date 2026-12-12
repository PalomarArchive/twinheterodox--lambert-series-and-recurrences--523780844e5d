module

public import PrimeProducts.Window

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

def tower (H e : ℕ) := 2^(H^e)

theorem budget (H e : ℕ) (hh : 4 ≤ H) (he : 0 < e) :
    H ≤ tower H e ∧ (tower H e)^H = tower H (e+1) ∧
    tower H e * tower H e ≤ tower H (e+1) ∧ 4*tower H e ≤ tower H (e+1) := by
  have h : H ≤ tower H e :=
    (Nat.le_self_pow he.ne' H).trans (Nat.lt_two_pow_self (n := H^e)).le
  have h' : (tower H e)^H = tower H (e+1) := by rw [tower,tower,← pow_mul,pow_succ H]
  have h'' : tower H e * tower H e ≤ tower H (e+1) := by
    rw [← sq,← h']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨h,h',h'',(Nat.mul_le_mul_right _ (hh.trans h)).trans h''⟩

theorem tower_step (H i j : ℕ) (hh : 4 ≤ H) (h : i ≤ j) : tower H i ≤ tower H j :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) h)

theorem cost (H D s : ℕ) (hh : 4 ≤ H) (hd : D ≤ H) (hs : s ≤ H) :
    2 * reserveBound D s H + D.factorial * D ≤ tower H 8 := by
  have hh₂ := (budget H 2 hh (by decide)).1
  have hf : D.factorial ≤ tower H 2 := by
    calc
      _ ≤ D^D := Nat.factorial_le_pow _
      _ ≤ (tower H 1)^H := by
        have := (budget H 1 hh (by decide)).1
        gcongr <;> omega
      _ = _ := (budget H 1 hh (by decide)).2.1
  have he : D*2^(s*H) ≤ tower H 3 := by
    apply le_trans _ (budget H 2 hh (by decide)).2.2.1
    exact Nat.mul_le_mul (hd.trans hh₂) (Nat.pow_le_pow_right (by decide)
      (by rw [sq];exact Nat.mul_le_mul_right _ hs))
  have hu : (D*2^(s*H))^H ≤ tower H 4 := (Nat.pow_le_pow_left he H).trans_eq
    (budget H 3 hh (by decide)).2.1
  have hv : ((D*2^(s*H))^H)^s ≤ tower H 5 := by
    apply le_trans _ (budget H 4 hh (by decide)).2.1.le
    exact (Nat.pow_le_pow_left hu _).trans
      (Nat.pow_le_pow_right (by unfold tower;positivity) hs)
  have hr : reserveBound D s H ≤ tower H 6 :=
    (Nat.mul_le_mul (hf.trans (tower_step _ _ 5 hh (by decide))) hv).trans
      (budget H 5 hh (by decide)).2.2.1
  have h₁ : D.factorial * D ≤ tower H 3 :=
    (Nat.mul_le_mul hf (hd.trans hh₂)).trans (budget H 2 hh (by decide)).2.2.1
  have h₂ := h₁.trans (tower_step _ _ 6 hh (by decide))
  exact le_trans (by omega : _ ≤ 4*tower H 6)
    ((budget H 6 hh (by decide)).2.2.2.trans (tower_step _ _ 8 hh (by decide)))

theorem cost_sample (H s T : ℕ) (hh : 4 ≤ H) (hs : s ≤ H) (ht : T ≤ H) :
    2*tower H 10 + 2*samplingBound (tower H 10) s T ≤ tower H 32 := by
  have h₁ : (tower H 10)^2 ≤ tower H 11 := by rw [sq];exact (budget H 10 hh (by decide)).2.2.1
  have h₂ : tower H 10 * 2^T ≤ tower H 11 := by
    apply le_trans _ (budget H 10 hh (by decide)).2.2.1
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (ht.trans (Nat.le_self_pow (by decide : 10 ≠ 0) H)))
  have h₃ (x m : ℕ) (hx : x ≤ tower H 11) (hm : m ≤ H) : x^m ≤ tower H 12 :=
    (Nat.pow_le_pow_left hx _).trans ((Nat.pow_le_pow_right (by unfold tower;positivity) hm).trans_eq
      (budget H 11 hh (by decide)).2.1)
  have h₄ : samplingBound (tower H 10) s T ≤ tower H 13 :=
    (Nat.mul_le_mul (h₃ _ _ h₁ hs) (h₃ _ _ h₂ ht)).trans (budget H 12 hh (by decide)).2.2.1
  have h₅ := tower_step H 10 13 hh (by decide)
  calc
    _ ≤ 4*tower H 13 := by omega
    _ ≤ _ := (budget H 13 hh (by decide)).2.2.2.trans (tower_step _ _ _ hh (by decide))

end PrimeProducts
