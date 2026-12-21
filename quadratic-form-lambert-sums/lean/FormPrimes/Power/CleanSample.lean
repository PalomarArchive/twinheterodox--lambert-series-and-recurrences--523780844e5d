module

public import FormPrimes.Power.ErrorUnion

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Screening
open Real Draws
variable {κ : Type} {D Q W J k l a h t e M r : ℕ} {P E : Finset ℕ}
  {F Z B σ C C' : ℝ} {R : Screening κ D} {A : κ → ℕ → Prop}

def compatible (R : Screening κ D) (E : Finset ℕ) (J M n : ℕ) :=
  ∀ x ∈ R.keys, ∀ i ∈ Icc 1 (4*J), ∀ e ∈ E, e ∣ ((R.row x i).value n).natAbs → e ∣ M

theorem compatible_of_survival (w : R.Conditions (slice P k Q h) result Q W F B)
    (H : R.ErrorData P E Q k J a t M σ) {v : Draws P k} (hv : v ∈ slice P k Q h)
    (hs : R.survives (result v)) (hn : v ∉ R.glitches P E Q k J a h t) :
    R.compatible E J M (result v) := by
  intro x hx i hi e he hd
  have ha : errorPart e t < a := lt_of_not_ge fun h' => hn
    (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
      ⟨e,mem_filter.mpr ⟨he,h'⟩,mem_filter.mpr ⟨hv,hd⟩⟩⟩⟩)
  apply H.cover.1 e he ha
  intro p pp hp
  have hm := (Nat.le_of_dvd (errorPart_pos (H.positive _ he) _) hp).trans ha.le
  rcases H.cover.2 with hu|hu
  · exact hm.trans hu
  have hi' := mem_Icc.mp hi
  have hcut : R.cutoff i ≤ R.cutoff (4*J) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hi'.2) _
  apply le_of_not_gt
  intro hl
  have ht := (log_le_log (by exact_mod_cast pp.pos) (Nat.cast_le.mpr hm)).trans hu
  have hc : (0:ℝ) < R.cutoff i := by exact_mod_cast R.cutoff_pos hi'.1
  obtain ⟨hu,hx'⟩ := R.protect hx (mem_Icc.mpr ⟨hi'.1,hi'.2.trans H.indices⟩) p pp
    (hcut.trans_lt hl) (ht.trans (div_le_div_of_nonneg_left (zero_le_one.trans R.time)
      (by positivity) (pow_le_pow_left₀ hc.le (Nat.cast_le.mpr hcut) _)))
  exact hs p hu (hx' ((R.row x i).root pp ((w.unit _ hv).of_dvd_right (dvd_prod_of_mem id hu))
    (hp.trans ((R.row x i).reduce_error (H.positive _ he) (H.lead x hx i hi e he) hd))))

theorem sample (u : Law (slice P k Q h) result Q F B)
    (w : R.Conditions (slice P k Q h) result Q W F B)
    (d : R.TailData (slice P k Q h) result Q W J r A B C')
    (G : ErrorBound P Q k l a D h F Z B σ C) (H : R.ErrorData P E Q k J a t M σ) :
    ∃ v ∈ slice P k Q h, R.compatible E J M (result v) ∧
      ∀ x ∈ R.keys, ∀ i ∈ Icc 1 R.H, A x i →
      (((R.row x i).value (result v)).natAbs.divisors.card:ℝ) ≤ (5/4:ℝ)^i := by
  obtain ⟨v,hv,hs,hn,hg⟩ := choose u w d (glitch_bound u w G H)
  exact ⟨v,hv,compatible_of_survival w H hv hs hn,hg⟩

end Modular.Screening

end PowerClasses
