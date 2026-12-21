module

public import PowerClasses.Masks

@[expose] public section
noncomputable section
namespace PowerClasses.Layers
open Finset Polynomial
open scoped Classical

variable {a : ℕ → ℤ} {i j r n : ℕ} {A : ℕ → Bool} {P : R[X]}
  {s t : Finset ℕ} {c d : ℕ → ℤ}

theorem diff_mix (s : Finset ℕ) (c a : ℕ → ℤ) (r : ℕ) :
    mix s c (difference r a) = difference r (mix s c a) := by
  ext n
  have h (i : ℕ) : dil i (difference r a) n = dil i a n - dil (2^r) (dil i a) n := by
    have hh : dil (2^r) (dil i a) = dil i (dil (2^r) a) := by
      rw [dil_dil,dil_dil,mul_comm i]
    rw [hh]
    by_cases hi : i ∣ n <;> simp [dil,hi,difference]
  simp only [difference,mix] at *
  simp_rw [h,mul_sub,sum_sub_distrib]
  by_cases hd : 2^r ∣ n <;> simp [dil,hd,mix]

theorem identity (ha : Classes A r) (hs : ∀ i ∈ s, 0 < i) (ht : ∀ i ∈ t, Odd i)
    (hz : ∀ n, 0 < n → group s t c d A n = 0) :
    ∃ M : R[X], (∀ {a : ℕ → ℤ} {P : R[X]}, Tracks a P → Tracks (mix s c a) (M * P)) ∧
      (M+C (D t d)) * mask A r = 2*(1-X)*(1-X^r)*C (D t d * O A) := by
  obtain ⟨M,hm⟩ := multiplier s c hs
  have h : Tracks (mix t d (difference r (reflect A)))
      (C (D t d) * (mask A r - 2*(1-X)*(1-X^r)*C (O A))) := by
    intro i;rw [coeff_C_mul,signed_mask ha i,D_mul ht]
  refine ⟨M,@hm,?_⟩
  have he := ((hm (mask_track ha)).add h).congr (g:=fun _ => 0) (by
    intro n hn
    rw [diff_mix,diff_mix]
    unfold group at hz
    have hh := hz n hn
    unfold difference dil
    split
    next hd =>
      have hu := hz _ (Nat.div_pos (Nat.le_of_dvd hn hd) (by positivity))
      linarith
    linarith)
  rw [map_mul]
  linear_combination he.unique tracks_zero

theorem mask_zero (hr : 0 < r) (A : ℕ → Bool) : (mask A r).coeff 0 = O A := by
  rw [mask_coeff,ite_eq_left hr];rfl

theorem O_ne (ha : ¬∀ n : ℕ, Odd n → A n = false) : O A ≠ 0 := by
  push Not at ha
  obtain ⟨n,hn,h⟩ := ha
  intro he
  have hv : O A n = 0 := by rw [he];rfl
  have hp : n ≠ 0 := fun h => by simp [h] at hn
  simp [O,at_odd hn,digit,h,hp] at hv

end PowerClasses.Layers
