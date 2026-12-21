module

public import FormPrimes.Axis

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

variable {p e f x y m r s n : ℤ} {t : Bool}

private theorem keep (hp : Prime p) (hx : IsRelPrime x y) (hy : ¬ p ∣ y) :
    IsRelPrime (p*x) y := by
  refine IsRelPrime.mul_left ?_ hx
  intro k hk hv
  rcases hp.irreducible.dvd_iff.mp hk with h | h
  · exact h
  exact (hy (h.dvd.trans hv)).elim

private theorem free (hp : Prime p) (hm : ¬p ∣ m) (h : t = true → IsRelPrime x y) :
    ∃ z, z ≡ y [ZMOD m] ∧ (t = true → IsRelPrime (p*x) z) := by
  by_cases hy : p ∣ y
  · refine ⟨y+m*x,?_,?_⟩
    · simp
    intro ht
    have hr := h ht
    refine keep hp ?_ ?_
    · intro k hk hl
      exact hr hk (by simpa using dvd_sub hl (dvd_mul_of_dvd_right hk m))
    intro hd
    have hm' : p ∣ m*x := by simpa using dvd_sub hd hy
    exact hp.not_isUnit (hr ((hp.dvd_mul.mp hm').resolve_left hm) hy)
  exact ⟨y,Int.ModEq.refl y,fun ht => keep hp (h ht) hy⟩

theorem step_axis (hp : Prime p) (hm : ¬p ∣ m) (hf : f ≠ 0 → ¬p ∣ f)
    (hpm : p ≡ 1 [ZMOD m]) :
    Axis e f t m r s n ↔ Axis e f t m r s (p^2*n) := by
  constructor
  · rintro ⟨x,y,hv,hx,hy,h⟩
    obtain ⟨z,hz,ht⟩ := free hp hm h
    refine ⟨p*x,z,?_,?_,hz.trans hy,ht⟩
    · rw [mul_pow,← mul_assoc,mul_comm f,mul_assoc,hv]; ring
    simpa using hpm.mul hx
  rintro ⟨x,y,hv,hx,hy,h⟩
  by_cases hf' : f = 0
  · refine ⟨x,y,?_,hx,hy,h⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    rw [mul_left_comm _ e n,← hv,hf',zero_mul,mul_zero]
  have h1 : p ∣ f*x^2 := by
    rw [hv]
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _) _
  obtain ⟨z,rfl⟩ := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h1).resolve_left (hf hf'))
  refine ⟨z,y,?_,?_,hy,fun ht => (h ht).of_dvd_left (dvd_mul_left _ _)⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    rw [mul_left_comm _ e n,← hv,mul_pow,mul_left_comm]
  have hz : p*z ≡ z [ZMOD m] := by simpa using hpm.mul_right z
  exact hz.symm.trans hx
end FormPrimes
