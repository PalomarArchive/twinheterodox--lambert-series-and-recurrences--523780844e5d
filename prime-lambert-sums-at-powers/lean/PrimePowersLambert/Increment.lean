module

public import PrimePowersLambert.Transfer

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def Good (p : ℕ) (f : ℕ → ℝ) : Prop :=
  periodic p f ∧ mean p f = 0 ∧ ∀ i, |f i| ≤ 1/16

theorem single (p : ℕ) (f : ℕ → ℝ) (hf : Good p f) :
    0 ≤ moment p f 2 ∧ |moment p f 3| ≤ moment p f 2 ∧
    moment p f 4 ≤ moment p f 2 / 256 := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity),?_,?_⟩
  · apply (mean_abs ..).trans
    apply mean_le;intro i _
    rw [abs_pow,pow_succ,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) ((hf.2.2 i).trans (by norm_num))
  · rw [div_eq_mul_inv, moment,moment,← mean_mul']
    apply mean_le;intro i _
    have h := pow_le_pow_left₀ (abs_nonneg _) (hf.2.2 i) 2
    rw [sq_abs] at h
    rw [show f i^4 = (f i)^2 * (f i)^2 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem mixed (R p : ℕ) (P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (hR : 10 ≤ R) (hp : 0 < p) (hl : p ≤ R) (hf : Good p f)
    (hc : P.card ≤ R) (hP : ∀ q ∈ P, p.Coprime q ∧ q ≤ R ∧ Good q (Z q))
    (u k : ℕ) (hk : k ≤ 3) :
    |mean (R^16) (fun i => f i ^ u * total P Z i ^ k) -
      moment p f u * moment (R^16) (total P Z) k| ≤ 1/(1000000*(R:ℝ)) := by
  refine transfer_small _ _ _ _ (fun i => f i ^ u) _ hk hR hp hl
    (fun i j h => congrArg (· ^ u) (hf.1 i j h)) ?_ hc ?_
  · intro i
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) ((hf.2.2 i).trans (by norm_num))
  intro q hq
  obtain ⟨h₁,h₂,h₃⟩ := hP q hq
  exact ⟨h₁,h₂,h₃.1,fun i => (h₃.2.2 i).trans (by norm_num)⟩

theorem increment (n p : ℕ) (f g : ℕ → ℝ) (δ : ℝ) (hn : 0 < n)
    (hf : Good p f) (hg : |mean n g| ≤ 1/1000000)
    (h : ∀ u k : ℕ, k ≤ 3 → |mean n (fun i => f i ^ u * g i ^ k) -
      moment p f u * moment n g k| ≤ δ) :
    |mean n f| ≤ δ ∧
    |moment n (fun i => f i+g i) 2 - (moment p f 2 + moment n g 2)| ≤ 3*δ ∧
    moment n (fun i => f i+g i) 4 ≤ moment n g 4 +
      (6*moment n g 2+4/1000)*moment p f 2 + 15*δ := by
  have h₁ := h 1 0 (by decide)
  have h₂ := abs_le.mp (h 2 0 (by decide))
  have h₃ := abs_le.mp (h 1 1 (by decide))
  have h₄ := (abs_le.mp (h 4 0 (by decide))).2
  have h₅ := (abs_le.mp (h 3 1 (by decide))).2
  have h₆ := (abs_le.mp (h 2 2 (by decide))).2
  have h₇ := (abs_le.mp (h 1 3 (by decide))).2
  have hm : moment p f 1 = 0 := by simpa [moment] using hf.2.1
  have hc : moment n g 0 = 1 := by simp [moment,mean_const hn]
  have he : moment n g 1 = mean n g := by simp [moment]
  simp only [hm,hc,he,pow_one,pow_zero,mul_one,zero_mul,sub_zero] at h₁ h₂ h₃ h₄ h₅ h₇
  refine ⟨h₁,?_,?_⟩
  · have heq : ∀ x y : ℝ, (x+y)^2 = x^2 + 2*(x*y) + y^2 := by intros;ring
    simp only [moment,heq,mean_add,mean_mul] at h₂ ⊢
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨hpos,ht,hs⟩ := single p f hf
    have hmul : moment p f 3 * mean n g ≤ moment p f 2 * (1/1000000) := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul ht hg (abs_nonneg _) hpos
    have heq : ∀ x y : ℝ, (x+y)^4 = x^4+4*(x^3*y)+6*(x^2*y^2)+4*(x*y^3)+y^4 := by
      intros;ring
    simp only [moment,heq,mean_add,mean_mul] at hpos hmul h₄ h₅ h₆ h₇ hs ⊢
    linarith

end PrimePowersLambert
