module

public import PrimePowersLambert.Periods

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def total (P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := ∑ q ∈ P, Z q i

theorem transfer (n p R k : ℕ) (P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (hp : 0 < p) (hf : periodic p f) (hu : ∀ i, |f i| ≤ 1)
    (hc : P.card ≤ R) (hP : ∀ q ∈ P, p.Coprime q ∧ q ≤ R ∧ periodic q (Z q) ∧ ∀ i, |Z q i| ≤ 1)
    (d : ℕ) (g : ℕ → ℝ) (hd : p.Coprime d) (hg : periodic d g) (hv : ∀ i, |g i| ≤ 1) :
    |mean n (fun i => f i * (g i * total P Z i ^ k)) -
      mean p f * mean n (fun i => g i * total P Z i ^ k)| ≤
      (R:ℝ)^k * (2*(d*(R:ℝ)^k)*p/n) := by
  induction k generalizing d g with
  | zero => simpa using split_mean n p d f g hp hd hf hg hu hv
  | succ k ih =>
    let G := fun q i => g i * Z q i * total P Z i ^ k
    have he : ∀ i, g i * total P Z i ^ (k+1) = ∑ q ∈ P, G q i := by
      intro i;rw [pow_succ',← mul_assoc]
      simp only [G,← sum_mul,← mul_sum,total]
    have he₁ : mean n (fun i => f i * (g i * total P Z i ^ (k+1))) =
        ∑ q ∈ P, mean n (fun i => f i * G q i) := by
      rw [← mean_sum n P (fun q i => f i * G q i)]
      simp only [he,mul_sum]
    have he₂ : mean n (fun i => g i * total P Z i ^ (k+1)) = ∑ q ∈ P, mean n (G q) := by
      rw [← mean_sum];simp only [he]
    rw [he₁,he₂,mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    let B := (R:ℝ)^k * (2*(d*(R:ℝ)^(k+1))*p/n)
    calc
      _ ≤ ∑ _q ∈ P, B := by
        apply sum_le_sum
        intro q hq
        obtain ⟨h₁,h₂,h₃,h₄⟩ := hP q hq
        have hper : periodic (d*q) (fun i => g i * Z q i) :=
          fun i j h => by dsimp;rw [hg i j (h.of_dvd (dvd_mul_right ..)),h₃ i j (h.of_dvd (dvd_mul_left ..))]
        have habs : ∀ i, |g i * Z q i| ≤ 1 := by
          intro i;rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hv i)).trans (h₄ i)
        apply (ih _ _ (hd.mul_right h₁) hper habs).trans
        unfold B
        rw [Nat.cast_mul,pow_succ' _ k,← mul_assoc (d:ℝ)]
        gcongr
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (P.card:ℝ) ≤ R)
          (by unfold B;positivity))
        unfold B;rw [← mul_assoc,← pow_succ']

theorem transfer_small (R p : ℕ) (P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (k : ℕ) (hk : k ≤ 3) (hR : 10 ≤ R) (hp : 0 < p) (hl : p ≤ R)
    (hf : periodic p f) (hu : ∀ i, |f i| ≤ 1)
    (hc : P.card ≤ R) (hP : ∀ q ∈ P, p.Coprime q ∧ q ≤ R ∧ periodic q (Z q) ∧ ∀ i, |Z q i| ≤ 1) :
    |mean (R^16) (fun i => f i * total P Z i ^ k) -
      mean p f * moment (R^16) (total P Z) k| ≤ 1/(1000000*(R:ℝ)) := by
  have ht := transfer (R^16) p R k P Z f hp hf hu hc hP 1 (fun _ => 1)
    (Nat.coprime_one_right p) (fun _ _ _ => rfl) (fun _ => by norm_num)
  simp only [one_mul,Nat.cast_one,Nat.cast_pow] at ht
  apply ht.trans
  have h₀ : (10:ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : (R:ℝ)^k ≤ (R:ℝ)^3 := pow_le_pow_right₀ (by linarith) hk
  have h₂ : (2000000:ℝ) ≤ (R:ℝ)^8 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) h₀ 8);norm_num
  calc
    _ ≤ (R:ℝ)^3 * (2*(R:ℝ)^3*R/(R:ℝ)^16) := by gcongr
    _ ≤ _ := by
      have h₃ : 0 < (R:ℝ) := by linarith
      field_simp
      nlinarith

end PrimePowersLambert
