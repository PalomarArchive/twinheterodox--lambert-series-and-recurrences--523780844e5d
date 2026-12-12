module

public import SparseLambert.Relations

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem doubled_even (a : ℕ → ℤ) (e : ℕ) : doubled a (2*e) = 2*a e := by
  simp [doubled]

theorem doubled_odd (a : ℕ → ℤ) (e : ℕ) : doubled a (2*e+1) = 0 := by
  simp [doubled,Nat.add_mod]

theorem doubled_mass (a : ℕ → ℤ) (ha : Summable (mass a)) :
    Summable (mass (doubled a)) := by
  apply Summable.even_add_odd
  · have he : (fun j => mass (doubled a) (2*j)) = mass a := by
      funext j
      simp [mass,doubled_even,abs_mul]
      by_cases h : j = 0
      · simp [h]
      field_simp
    rwa [he]
  · simp [mass,doubled_odd]

theorem doubled_sum (a : ℕ → ℤ) (b : ℕ) (hb : 2 ≤ b) (ha : Summable (mass a)) :
    HasSum (fun e => (2:ℝ)*a e/((b:ℝ)^(2*e)-1)) (value b (doubled a)) := by
  have hu := convergence b (doubled a) hb (doubled_mass a ha) 0
  have hv := hu.comp_injective (i := fun i => 2*i)
    (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)
  have hz : HasSum (fun i => term b (doubled a) 0 (2*i+1)) 0 := by
    simp [term,doubled_odd]
  have h := (HasSum.even_add_odd (f := term b (doubled a) 0) hv.hasSum hz).tsum_eq
  rw [at_zero,series,h,add_zero]
  simpa [Function.comp_def,term,doubled_even,kernel,div_eq_mul_inv] using hv.hasSum

theorem adjusted (a p : ℕ → ℤ) (b : ℕ) (hb : 2 ≤ b)
    (ha : Summable (mass a)) (hp : Summable (mass p)) :
    Summable (mass (fun e => a e - doubled p e)) ∧
    value b (fun e => a e - doubled p e) =
      ∑' e, ((a e : ℝ)/((b:ℝ)^e-1) - 2*p e/((b:ℝ)^(2*e)-1)) := by
  have hd := doubled_mass p hp
  have hh : ∀ f, Summable (mass f) → HasSum (fun e => (f e:ℝ)/((b:ℝ)^e-1)) (value b f) := by
    intro f hf;rw [at_zero,series]
    have hs := (convergence b f hb hf 0).hasSum
    unfold term at hs
    simpa [term,kernel,div_eq_mul_inv] using hs
  constructor
  · apply Summable.of_nonneg_of_le (mass_pos _) _ (ha.add hd)
    intro i
    simp only [mass,Int.cast_sub,← add_div]
    exact div_le_div_of_nonneg_right (abs_sub ..) (by positivity)
  rw [((hh a ha).sub (doubled_sum p b hb hp)).tsum_eq]
  unfold value
  simpa [Int.cast_sub,sub_div,value] using ((hh a ha).sub (hh _ hd)).tsum_eq

theorem identity (x y : ℝ) (h : 2 ≤ x) :
    y/(x-1) - 2*y/(x^2-1) = y/(x+1) := by
  have h₁ : x-1 ≠ 0 := by linarith
  have h₂ : x^2-1 ≠ 0 := by nlinarith
  have h₃ : x+1 ≠ 0 := by linarith
  field_simp;ring

end SparseLambert
