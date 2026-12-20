module
public import FixedShifts.Heights

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Filter Finset

variable {k i a s e W : ℕ}

theorem log_cost (ha : 4 ≤ a) (hb : 2 ≤ k) (hs : s ≤ k) (he : e ≤ k)
    (hc : 256*k*k < a) :
    (2*a+k)*e + loss s (a+1) < 4^a := by
  have hk : k ≤ a := by nlinarith
  have hu : 1 ≤ a := by omega
  have he' : (2*a+k)*e ≤ 3*a*k := Nat.mul_le_mul (by omega) he
  have hd : loss s (a+1) ≤ loss k (2*a) := by unfold loss; gcongr <;> omega
  refine lt_of_le_of_lt (Nat.add_le_add he' hd) ?_
  refine lt_of_lt_of_le ?_ (cube a ha)
  have h₁ : 3*a*k ≤ 3*a*k*a := Nat.le_mul_of_pos_right _ hu
  have h₂ : k ≤ k*k := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ := Nat.mul_le_mul_right (a^2) h₂
  have h₄ := Nat.mul_lt_mul_of_pos_right hc (show 0 < a^2 by positivity)
  unfold loss
  linarith only [h₁,h₃,h₄,Nat.zero_le (k*a^2)]

theorem spare (k e : ℕ) :
    ∀ᶠ i in atTop, (i+1)^e * 2^loss (size k) (height k i+1) < cut k i := by
  let c := scale k + e + size k + 4
  filter_upwards [eventually_ge_atTop (4^(256*c*c+4)*denom (size k))] with i hi
  have hh := height_large hi
  have hscale : scale k ≤ 2^c := (show scale k ≤ c by unfold c;omega).trans
    Nat.lt_two_pow_self.le
  have hi' : i+1 ≤ 2^(2*height k i+c) := by
    rw [pow_add,pow_mul]
    exact (show i+1 ≤ i+k+1 by omega).trans ((level_upper k i).trans
      (Nat.mul_le_mul_left _ hscale))
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi' e)) ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide)
    (log_cost (k:=c) (by omega) (by unfold c;omega)
      (by unfold c;omega) (by unfold c;omega) (by omega))

theorem charge {m : ℕ} (hi : 5 ≤ i) (hs : s ≤ i) (hw : W ≤ i) (he : 1 ≤ e)
    (hm : m ≤ (i+1)^e) :
    factor s m * (4*W) ≤ (i+1)^(e+5) := by
  have hb := Nat.le_self_pow (show e ≠ 0 by omega) (i+1)
  have h : s*3+m*2 ≤ 5*(i+1)^e := by omega
  calc
    _ ≤ (i+1)*(5*(i+1)^e)*(4*(i+1)) := by unfold factor; gcongr <;> omega
    _ = (i+1)^e*(20*(i+1)^2) := by ring
    _ ≤ (i+1)^e*((i+1)^3*(i+1)^2) := by
      have ht := Nat.pow_le_pow_left (show 6 ≤ i+1 by omega) 3
      gcongr
      omega
    _ = _ := by rw [← pow_add, ← pow_add]

theorem abundant (k e : ℕ) (he : 1 ≤ e) :
    ∀ᶠ i in atTop, denom (size k) ≤ i ∧ i < cut k i ∧
    ∀ W ≤ i, ∀ A : Finset ℕ, #A ≤ (i+1)^e →
      factor (size k) #A * (4*W*2^loss (size k) (height k i+1)) < cut k i := by
  filter_upwards [spare k (e+5), eventually_ge_atTop (denom (size k)),
    eventually_ge_atTop (size k), eventually_ge_atTop 5] with i h hd hs hi
  refine ⟨hd, ?_, ?_⟩
  · exact lt_of_le_of_lt ((Nat.le_succ i).trans
      ((Nat.le_self_pow (by omega : e+5 ≠ 0) _).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))) h
  intro W hw A ha
  rw [← mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (charge hi hs hw he ha)) h

end FixedShifts.Screen
