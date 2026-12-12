module

public import PrimePowersLambert.Means

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

theorem pair_formula (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    mean n (fun i => mean n (fun j => (f i-f j)^2 - (f i-f j)^4)) =
      2*moment n f 2 - 2*(mean n f)^2 - 2*moment n f 4 +
      8*mean n f*moment n f 3 - 6*(moment n f 2)^2 := by
  have e : ∀ x y : ℝ, (x-y)^2 - (x-y)^4 =
      x^2 + y^2 - 2*(x*y) - x^4 - y^4 + 4*(x*y^3) + 4*(x^3*y) - 6*(x^2*y^2) := by
    intro x y;ring
  simp only [e,mean_sub,mean_add,mean_const hn,mean_mul,mean_mul',moment]
  ring

theorem lower_gap (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ)
    (h₁ : |mean n f| ≤ 1/1000)
    (h₂ : 8/100 ≤ moment n f 2) (h₃ : moment n f 2 ≤ 9/100)
    (h₄ : moment n f 4 ≤ 25/1000) :
    1/25 ≤ mean n (fun i => mean n (fun j => (f i-f j)^2 - (f i-f j)^4)) := by
  have ha : |moment n f 3| ≤ 2 := by
    calc
      _ ≤ mean n (fun i => |f i ^ 3|) := mean_abs ..
      _ ≤ mean n (fun i => 1+f i ^ 4) := by
        apply mean_le;intro i _
        rw [abs_pow, show f i^4=|f i|^4 by rw [show 4=2*2 by decide,pow_mul,pow_mul,sq_abs]]
        rcases le_total |f i| 1 with h|h
        · have : |f i|^3 ≤ 1 := pow_le_one₀ (abs_nonneg _) h
          nlinarith [pow_nonneg (abs_nonneg (f i)) 4]
        have := pow_le_pow_right₀ h (by decide : 3 ≤ 4)
        linarith
      _ ≤ _ := by rw [mean_add,mean_const hn];unfold moment at h₄;linarith
  have hmul : |mean n f * moment n f 3| ≤ (1/1000:ℝ)*2 := by
    rw [abs_mul];exact mul_le_mul h₁ ha (abs_nonneg _) (by norm_num)
  have hm := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at hm
  have hn' := pow_le_pow_left₀ (by linarith) h₃ 2
  rw [pair_formula n hn f]
  linarith [(abs_le.mp hmul).1]

theorem distinguish (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ)
    (h₁ : |mean n f| ≤ 1/1000)
    (h₂ : 8/100 ≤ moment n f 2) (h₃ : moment n f 2 ≤ 9/100)
    (h₄ : moment n f 4 ≤ 25/1000) (c : ℝ) (z : ℕ → ℤ) :
    1/100 ≤ mean n (fun i => |f i-c-z i|) := by
  let g := fun i => |f i-c-z i|
  have hu : ∀ i j, (f i-f j)^2 - (f i-f j)^4 ≤ 2*(g i + g j) := by
    intro i j
    have h := integer_test (f i-f j) (z i-z j)
    rw [Int.cast_sub, show f i - f j - ((z i:ℝ) - z j) =
      (f i-c-z i) - (f j-c-z j) by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_sub ..) (by norm_num))
  have he : 1/25 ≤ mean n (fun i => mean n (fun j => 2*(g i+g j))) :=
    (lower_gap n hn f h₁ h₂ h₃ h₄).trans
      (mean_le n (fun i _ => mean_le n (fun j _ => hu i j)))
  simp only [mean_mul,mean_add,mean_const hn] at he
  change 1/100 ≤ mean n g
  linarith

end PrimePowersLambert
