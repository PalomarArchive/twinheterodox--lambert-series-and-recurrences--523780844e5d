module

public import PrimePowersLambert.Means

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def periodic (p : ℕ) (f : ℕ → ℝ) : Prop := ∀ i j : ℕ, i ≡ j [MOD p] → f i = f j

theorem resample (p d i : ℕ) (f : ℕ → ℝ) (hp : 0 < p) (hc : p.Coprime d)
    (hf : periodic p f) : mean p (fun r => f (i+d*r)) = mean p f := by
  let u := fun r => (i+d*r)%p
  have hinj : Set.InjOn u (range p : Set ℕ) := by
    intro j hj k hk hh
    have h : j % p = k % p :=
      Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl i) (show i+d*j ≡ i+d*k [MOD p] from hh))
    rwa [Nat.mod_eq_of_lt (mem_range.mp hj),Nat.mod_eq_of_lt (mem_range.mp hk)] at h
  have he : (range p).image u = range p := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hinj).ge
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have hh : (∑ r ∈ range p, f (u r)) = ∑ r ∈ range p, f r := by rw [← sum_image hinj,he]
  simp only [mean]
  rw [← hh]
  congr 1
  exact sum_congr rfl (fun _ _ => hf _ _ (Nat.mod_modEq ..).symm)

theorem shifted (n k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |mean n f - mean n (fun i => f (i+k))| ≤ 2*k/(n:ℝ) := by
  have hl : ∀ t, |∑ i ∈ range k, f (t+i)| ≤ k := by
    intro t
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (s := range k) (fun i _ => hf (t+i))
  have he : ∑ i ∈ range n, f i - ∑ i ∈ range n, f (i+k) =
      ∑ i ∈ range k, f i - ∑ i ∈ range k, f (n+i) := by
    simp_rw [add_comm _ k]
    have h := sum_range_add f n k
    rw [add_comm n k, sum_range_add] at h
    linarith
  have h₀ := hl 0
  simp only [zero_add] at h₀
  rw [mean,mean,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),he]
  exact div_le_div_of_nonneg_right ((abs_sub ..).trans (by linarith [hl n])) (by positivity)

theorem mean_comm (n m : ℕ) (f : ℕ → ℕ → ℝ) :
    mean n (fun i => mean m (f i)) = mean m (fun j => mean n (fun i => f i j)) := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

theorem split_mean (n p d : ℕ) (f g : ℕ → ℝ) (hp : 0 < p)
    (hc : p.Coprime d) (hf : periodic p f) (hg : periodic d g)
    (hu : ∀ i, |f i| ≤ 1) (hv : ∀ i, |g i| ≤ 1) :
    |mean n (fun i => f i * g i) - mean p f * mean n g| ≤ 2*d*p/(n:ℝ) := by
  let F := fun i => f i*g i
  have h₁ : ∀ i, |F i| ≤ 1 := by
    intro i;unfold F;rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu i)).trans (hv i)
  have h₂ : ∀ i, mean p (fun r => F (i+d*r)) = mean p f * g i := by
    intro i
    have he : ∀ r, g (i+d*r) = g i := fun r => hg _ _ (Nat.add_mul_mod_self_left ..)
    simp only [F,he,mean_mul',resample p d i f hp hc hf]
  have h₃ : mean p (fun r => mean n (fun i => F (i+d*r))) = mean p f * mean n g := by
    rw [mean_comm p n (fun r i => F (i+d*r))]
    simp only [h₂,mean_mul]
  have h₄ : mean n F - mean p f * mean n g =
      mean p (fun r => mean n F - mean n (fun i => F (i+d*r))) := by
    rw [mean_sub,mean_const hp,h₃]
  change |mean n F - _| ≤ _
  rw [h₄]
  apply (mean_abs ..).trans
  apply le_trans _ (mean_const hp _).le
  refine mean_le _ (fun r hr => (shifted n (d*r) F h₁).trans ?_)
  rw [Nat.cast_mul,← mul_assoc]
  gcongr

end PrimePowersLambert
