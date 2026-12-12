module

public import PrimePowersLambert.Cyclotomic

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

theorem power_converges (b j : ℕ) (a : ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b) (hj : 0 < j)
    (hw : ∀ p, Nat.Prime p → |(a p:ℝ)| ≤ J) :
    Summable (fun p => (primePart a p:ℝ) / ((b:ℝ)^(j*p)-1)) := by
  obtain ⟨hr,hr',_⟩ := base b hb
  have hc := mask_period j j a J hj (dvd_refl _) hw
  have h : Summable (component (b:ℝ)⁻¹ (mask j j a) 0) :=
    (entries _ _ _ _ hc hr (by linarith) 0).prod_symm.prod
  exact h.congr fun p => mask_component j b j p a hb hj (dvd_refl _)

theorem numerator_converges (b d : ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b) (hd : 0 < d)
    (hw : ∀ i < d, ∀ p, Nat.Prime p → |(a i p:ℝ)| ≤ J) :
    Summable (fun p => (∑ i ∈ range d, (primePart (a i) p:ℝ)*((b:ℝ)^p)^i) /
      ((b:ℝ)^(d*p)-1)) := by
  obtain ⟨hr,hr',_⟩ := base b hb
  have hc := regular_rotated d a J hd hw
  have h : Summable (component (b:ℝ)⁻¹ (rotated d a) 0) :=
    (entries _ _ _ _ hc hr (by linarith) 0).prod_symm.prod
  exact h.congr fun p => rotated_component b d p a hb hd

end PrimePowersLambert
