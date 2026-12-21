module

public import FormPrimes.Power.Sift

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Law

variable {ι κ : Type} {T : Finset ι} {y : ι → ℕ} {Q : ℕ} {F B : ℝ}
  (u : Law T y Q F B)

theorem native (x : Tone) (hc : x.level.Coprime Q) (hf : (x.level:ℝ) ≤ F) :
    ‖∑ v ∈ T, x.atNat (y v)‖ ≤ u.bound x * T.card := by
  have : NeZero x.level := ⟨x.pos.ne'⟩
  have he : Tone.reduce x.χ = x := by
    have hh : x.lift (dvd_refl x.level) = x.χ := by simp [Tone.lift]
    rw [← hh,Tone.reduce_lift]
  have hr := u.eval x.level hc hf x.χ
  rw [he] at hr
  exact hr

/-- Sum only over actual conductors. The index set can be enlarged
afterwards as long as the new weights are nonnegative. -/
theorem estimate (J : Finset κ) (x : κ → Tone) (z : κ → ℕ → ℂ)
     (c : κ → ℂ) (w : Tone → ℝ)
    (hx : Function.Injective x) (hw : ∀ a, 0 ≤ w a)
    (h : ∀ i ∈ J, c i ≠ 0 → (x i).level.Coprime Q ∧ ((x i).level:ℝ) ≤ F ∧
      ‖c i‖ ≤ w (x i) ∧ ‖∑ v ∈ T, z i (y v)‖ ≤ u.bound (x i) * T.card) :
    ∃ I : Finset Tone, (∀ a ∈ I, a.level.Coprime Q ∧ (a.level:ℝ) ≤ F) ∧
      ‖∑ v ∈ T, ∑ i ∈ J, c i * z i (y v)‖ ≤
        (∑ a ∈ I, w a * u.bound a) * T.card := by
  let K := J.filter fun i => c i ≠ 0
  have hh (i) (hi : i ∈ K) := h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  refine ⟨K.image x,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ⟨(hh _ hi).1,(hh _ hi).2.1⟩
  · rw [sum_comm,sum_image hx.injOn,sum_mul,← sum_subset (filter_subset (fun i => c i ≠ 0) J)
      (fun i hi hn => by simp [show c i = 0 from Classical.byContradiction fun he => hn (mem_filter.mpr ⟨hi,he⟩)])]
    refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [← mul_sum,norm_mul,mul_assoc]
    exact mul_le_mul (hh _ hi).2.2.1 (hh _ hi).2.2.2
      (norm_nonneg _) (hw _)

/-- Sum only over actual conductors. The index set can be enlarged
afterwards as long as the new weights are nonnegative. -/
theorem integrate (J : Finset κ) (x : κ → Tone) (c : κ → ℂ) (w : Tone → ℝ)
    (hx : Function.Injective x) (hw : ∀ a, 0 ≤ w a)
    (h : ∀ i ∈ J, c i ≠ 0 → (x i).level.Coprime Q ∧ ((x i).level:ℝ) ≤ F ∧ ‖c i‖ ≤ w (x i)) :
    ∃ I : Finset Tone, (∀ a ∈ I, a.level.Coprime Q ∧ (a.level:ℝ) ≤ F) ∧
      ‖∑ v ∈ T, ∑ i ∈ J, c i * (x i).atNat (y v)‖ ≤
        (∑ a ∈ I, w a * u.bound a) * T.card := by
  refine u.estimate J x (fun i => (x i).atNat) c w hx hw ?_
  intro i hi he
  obtain ⟨hc,hf,hw'⟩ := h i hi he
  exact ⟨hc,hf,hw',u.native _ hc hf⟩

end Law

namespace Modular.Frame

variable {S : Finset ℕ} {L : Frame S} {f : ℕ → ℝ} {x : L.I → ℂ} {R : ℝ}

def coeff (L : Frame S) (x : L.I → ℂ) (i : L.I) :=
  x i / (Real.sqrt ((L.tone i).level:ℝ):ℂ)

theorem coeff_norm (L : Frame S) (x : L.I → ℂ) (i : L.I) :
    ‖L.coeff x i‖ = ‖x i‖ / Real.sqrt ((L.tone i).level:ℝ) := by
  rw [coeff,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem Shows.expression (H : L.Shows f x R) (n : ℕ) (hn : n.Coprime (packet S)) :
    (f n:ℂ) = ∑ i, L.coeff x i * (L.tone i).atNat n := by
  rw [H.eval n hn]
  exact sum_congr rfl fun i _ => by unfold coeff kernel; ring

theorem Shows.remainder (H : L.Shows f x R) (n : ℕ) (hn : n.Coprime (packet S)) :
    (f n:ℂ)-x L.main =
      ∑ i ∈ univ.erase L.main, L.coeff x i * (L.tone i).atNat n := by
  rw [H.expression n hn,← add_sum_erase _ _ (mem_univ L.main)]
  simp [coeff,L.principal,L.unit]

end Modular.Frame

end PowerClasses
