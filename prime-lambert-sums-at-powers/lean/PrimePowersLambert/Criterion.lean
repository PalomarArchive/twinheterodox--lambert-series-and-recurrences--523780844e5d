module

public import PrimePowersLambert.Isolation

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

theorem integral_finite (D b : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hb : 2 ≤ b) (h : whole (tail (b:ℝ)⁻¹ c 0)) : {p | active c p}.Finite := by
  by_contra hi
  obtain ⟨hr,hr',hbr⟩ := base b hb
  have hs := integral_cost D b _ _ _ hc hr hr' hbr h
  obtain ⟨p,k,hp,hd,h₀,hk,hk',ε,hε,he,hl,hu⟩ := separated _ _ _ _ hc hr (by linarith) hi
  obtain ⟨n,hn,hp',z,hz⟩ := approximate_integer _ b p k _ _ hc hb hs hp.1 hd h₀ hk'.le h ε hε
  obtain ⟨h₁,h₂⟩ := switched _ (b:ℝ)⁻¹ _ _ hc _ _ _ hn hp.1 hk hk' hp'
  have ha := approximation _ _ _ _ hc hr (by linarith) n p (p-1)
  have ha' := approximation _ _ _ _ hc hr (by linarith) 0 p (p-1)
  rw [h₁,Nat.sub_add_cancel hp.1.pos] at ha
  rw [h₂,Nat.sub_add_cancel hp.1.pos] at ha'
  apply gap z _ ε hε hl hu
  rw [abs_le] at ha ha' hz ⊢
  constructor <;> linarith

theorem finite_rational (D b : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hb : 2 ≤ b) (hf : {p | active c p}.Finite) :
    ∃ q : ℚ, tail (b:ℝ)⁻¹ c 0 = q := by
  obtain ⟨hr,hr',hbr⟩ := base b hb
  obtain ⟨N,hN⟩ := hf.bddAbove
  let n := D*N.factorial
  have hn : 0 < n := Nat.mul_pos hc.1 (Nat.factorial_pos _)
  have he : tail (b:ℝ)⁻¹ c n = tail (b:ℝ)⁻¹ c 0 := by
    rw [expansion _ _ _ _ hc hr (by linarith),expansion _ _ _ _ hc hr (by linarith)]
    apply tsum_congr
    intro p
    by_cases hp : active c p
    · exact component_period _ _ _ _ hc n p (dvd_mul_right ..)
        (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.1.pos (hN hp)) _)
    rw [absent _ _ _ _ hp,absent _ _ _ _ hp]
  obtain ⟨z,hz⟩ := translated _ _ _ _ _ hc hr (by linarith) hbr n
  rw [he] at hz
  refine ⟨(z:ℚ)/((b:ℚ)^n-1),?_⟩
  push_cast
  apply (eq_div_iff (by linarith [SparseLambert.power b n hb hn] : (b:ℝ)^n-1 ≠ 0)).mpr
  linarith

theorem periodic_criterion (D b : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hb : 2 ≤ b) : (∃ q : ℚ, tail (b:ℝ)⁻¹ c 0 = q) ↔ {p | active c p}.Finite := by
  refine ⟨?_,finite_rational D b J c hc hb⟩
  rintro ⟨q,hq⟩
  have hf := integral_finite _ b _ _ (regular_scaled _ _ _ _ hc q.den_pos) hb
    (clear_rational _ _ q hq)
  apply hf.subset
  rintro p ⟨hp,k,hk⟩
  exact ⟨hp,k,mul_ne_zero (by exact_mod_cast q.den_ne_zero) hk⟩

end PrimePowersLambert
