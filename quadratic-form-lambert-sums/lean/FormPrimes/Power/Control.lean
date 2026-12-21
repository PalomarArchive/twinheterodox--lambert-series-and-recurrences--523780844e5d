module

public import FormPrimes.Power.Envelope

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open DirichletCharacter

variable {P : Finset ℕ} {k Q : ℕ} [NeZero Q] {F L D ρ η M R : ℝ} {I : Finset Tone}

theorem Marker.cut (hm : Marker P Q L ρ)
    (hF : 1 ≤ F) (hD : F ≤ D)
    (hg : F*Q ≤ D ∨ F^2 ≤ D ∨ F^2 ≤ L)
    {x : Tone} (hx : x.level.Coprime Q) (hf : (x.level:ℝ) ≤ F)
    {ψ : DC Q} (ht : D < ((twistedTone x ψ).level:ℝ)) : bias P (twistedTone x ψ) ≤ ρ := by
  have hq : (ψ.conductor:ℝ) ≤ Q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos Q) (conductor_dvd_level ψ)
  have hf' := zero_le_one.trans hF
  rw [twistedTone_level hx,Nat.cast_mul] at ht
  have ho : 1 < ψ.conductor := by
    by_contra! h
    have he : (ψ.conductor:ℝ) ≤ 1 := by exact_mod_cast h
    exact ht.not_ge ((mul_le_of_le_one_right (by positivity) he).trans (hf.trans hD))
  refine hm _ _ ho (conductor_dvd_level ψ) ?_ ?_
  · rw [twistedTone_level hx]; exact dvd_mul_left _ _
  rw [twistedTone_level hx,Nat.cast_mul]
  rcases le_total F (ψ.conductor:ℝ) with hh|hh
  · rw [show (ψ.conductor:ℝ)^2 = _ from sq _]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_right (hf.trans hh) (Nat.cast_nonneg _))
  have hs : (x.level:ℝ)*ψ.conductor ≤ F^2 := by rw [sq]; gcongr
  rcases hg with hg|hg|hg
  · exact False.elim (ht.not_ge ((mul_le_mul hf hq (by positivity) hf').trans hg))
  · exact False.elim (ht.not_ge (hs.trans hg))
  exact le_max_of_le_left (hs.trans hg)

theorem envelope_sum (hm : Marker P Q L ρ) (hR : 0 ≤ R) (he : 0 ≤ η)
    (hF : 1 ≤ F) (hD : F ≤ D) (hg : F*Q ≤ D ∨ ρ ≤ R ∧ (F^2 ≤ D ∨ F^2 ≤ L))
    (hI : ∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ F)
    (hs : ∀ A : Finset Tone, (∀ x ∈ A, (x.level:ℝ) ≤ D) → ∑ x ∈ A, bias P x ^ k ≤ M) :
    ∑ x ∈ I, envelope P Q k η x ≤ 4 * (M + F^2 * Q * (R^k + η^k)) := by
  let J := (I ×ˢ (univ : Finset (DC Q)))
  let g (p : Tone × DC Q) := twistedTone p.1 p.2
  let A := J.filter fun p => ((g p).level:ℝ) ≤ D
  have hg' : Set.InjOn g ↑A := by
    rintro ⟨x,ψ⟩ h₁ ⟨y,φ⟩ h₂ ht
    obtain ⟨h,h'⟩ := twistedTone_inj (hI x (mem_product.mp (mem_filter.mp h₁).1).1).1
      (hI y (mem_product.mp (mem_filter.mp h₂).1).1).1 (ψ:=ψ) (φ:=φ) ht
    exact Prod.ext h h'
  have ha : ∑ p ∈ A, bias P (g p) ^ k ≤ M := by
    rw [← sum_image (f:=fun x => bias P x ^ k) hg']
    exact hs _ fun _ h => by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hp).2
  have ht : (J.card:ℝ) ≤ F^2 * Q := by
    unfold J
    rw [card_product,card_univ,Nat.cast_mul]
    exact mul_le_mul (tone_count (zero_le_one.trans hF) (fun x h => (hI x h).2))
      (by exact_mod_cast char_count Q) (by positivity) (by positivity)
  have hb (p) (hp : p ∈ J) : bias P (g p) ^ k + η^k ≤
      (if ((g p).level:ℝ) ≤ D then bias P (g p)^k else 0) + (R^k + η^k) := by
    split_ifs with h
    · linarith [pow_nonneg hR k]
    have hx := hI p.1 (mem_product.mp hp).1
    have hh : bias P (g p) ≤ R := by
      rcases hg with hg | ⟨hr,hg⟩
      · exfalso
        apply h
        unfold g
        rw [twistedTone_level hx.1,Nat.cast_mul]
        exact le_trans (mul_le_mul hx.2
          (show (p.2.conductor:ℝ) ≤ Q by
            exact_mod_cast Nat.le_of_dvd (NeZero.pos Q) (conductor_dvd_level p.2))
          (by positivity) (zero_le_one.trans hF)) hg
      exact (hm.cut hF hD (Or.inr hg) hx.1 hx.2 (ψ:=p.2) (lt_of_not_ge h)).trans hr
    rw [zero_add]
    exact add_le_add (pow_le_pow_left₀ (bias_nn ..) hh _) le_rfl
  unfold envelope
  rw [← mul_sum,← sum_product']
  refine mul_le_mul_of_nonneg_left ((sum_le_sum hb).trans ?_) (by norm_num)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add ha (mul_le_mul_of_nonneg_right ht (by positivity))

end PowerClasses
