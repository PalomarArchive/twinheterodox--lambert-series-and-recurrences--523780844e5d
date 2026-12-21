module

public import FormPrimes.Power.Law

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open DirichletCharacter Real

namespace Law

variable {ι : Type} {T : Finset ι} {y : ι → ℕ} {Q n : ℕ} {F B : ℝ}
  (u : Law T y Q F B) [NeZero n]

theorem at_level (hc : n.Coprime Q) (hf : (n:ℝ) ≤ F) :
    ∑ χ : DC n, u.bound (Tone.reduce χ) ≤ B*(n:ℝ)^(1/4:ℝ) := by
  let I := (univ : Finset (DC n)).image Tone.reduce
  have hi (x : Tone) (h : x ∈ I) : x.level ∣ n := by
    obtain ⟨χ,_,rfl⟩ := mem_image.mp h
    exact conductor_dvd_level χ
  have he (x) (h : x ∈ I) : (x.level:ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos n) (hi x h)
  have ht := u.total I (fun x h => ⟨hc.of_dvd_left (hi x h),(he x h).trans hf⟩)
  rw [← sum_image (f:=u.bound) Tone.reduce_inj.injOn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun x hx => ?_
  have hp : 0 < (x.level:ℝ) := by exact_mod_cast x.pos
  exact le_trans (div_mul_cancel₀ _ (rpow_pos_of_pos hp (1/4:ℝ)).ne').symm.le
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le (he x hx) (by norm_num))
      (div_nonneg (u.nn _) (by positivity)))

include u

theorem point (hc : n.Coprime Q) (hf : (n:ℝ) ≤ F)
    {a : ZMod n} (ha : IsUnit a) :
    ((T.filter fun v => a = (y v:ZMod n)).card:ℝ) ≤
      B*(n:ℝ)^(1/4:ℝ)/n.totient * T.card := by
  have hn : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  have hh : ((T.filter fun v => a = (y v:ZMod n)).card:ℂ) * n.totient =
      ∑ χ : DC n, χ a⁻¹ * ∑ v ∈ T, χ (y v) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [sum_char_inv_mul_char_eq ℂ ha]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,← Complex.norm_natCast,← Complex.norm_natCast n.totient,
    ← norm_mul,hh]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (u.at_level hc hf) (Nat.cast_nonneg T.card)))
  rw [sum_mul]
  refine sum_le_sum fun χ _ => ?_
  rw [norm_mul]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _ _)) (u.eval n hc hf χ)

theorem classes (hc : n.Coprime Q) (hf : (n:ℝ) ≤ F)
    (R : Finset (ZMod n)) (hr : ∀ a ∈ R, IsUnit a) :
    ((T.filter fun v => (y v:ZMod n) ∈ R).card:ℝ) ≤
      R.card * (B*(n:ℝ)^(1/4:ℝ)/n.totient * T.card) := by
  let f (a : ZMod n) := T.filter fun v => a = (y v:ZMod n)
  have ht : (T.filter fun v => (y v:ZMod n) ∈ R) ⊆ R.biUnion f := fun v hv =>
    mem_biUnion.mpr ⟨_,(mem_filter.mp hv).2,mem_filter.mpr ⟨(mem_filter.mp hv).1,rfl⟩⟩
  have he := (card_le_card ht).trans card_biUnion_le
  refine le_trans (b:=∑ a ∈ R, ((f a).card:ℝ)) (by exact_mod_cast he) ?_
  simpa [f] using sum_le_sum (fun a h => u.point hc hf (hr a h))

end Law

end PowerClasses
