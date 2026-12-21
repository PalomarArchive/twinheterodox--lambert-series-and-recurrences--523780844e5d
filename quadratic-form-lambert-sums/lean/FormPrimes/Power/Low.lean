module

public import FormPrimes.Power.Bias
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Real Sieve
open scoped Classical

variable {I : Finset Tone} {P : Finset ℕ} {F Z ε : ℝ}

theorem char_count (m : ℕ) [NeZero m] : Fintype.card (DC m) ≤ m := by
  rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact Nat.totient_le m

theorem tone_count (hF : 0 ≤ F) (hI : ∀ x ∈ I, (x.level:ℝ) ≤ F) : (I.card:ℝ) ≤ F^2 := by
  have hh : Set.MapsTo Tone.level (↑I) ↑(Icc 1 ⌊F⌋₊) :=
    fun x h => mem_Icc.mpr ⟨x.pos,Nat.le_floor (hI x h)⟩
  have he : I.card ≤ ⌊F⌋₊^2 := by
    rw [card_eq_sum_card_fiberwise hh]
    have hx : ⌊F⌋₊^2 = ∑ _m ∈ Icc 1 ⌊F⌋₊, ⌊F⌋₊ := by simp [Nat.card_Icc,sq]
    rw [hx]
    apply sum_le_sum
    intro m hm
    have h0 : NeZero m := ⟨Nat.ne_of_gt (mem_Icc.mp hm).1⟩
    have hsub : I.filter (fun x => x.level = m) ⊆
        (univ : Finset (DC m)).image Tone.reduce := by
      intro x h
      have hl := (mem_filter.mp h).2
      have hd : x.level ∣ m := dvd_of_eq hl
      exact mem_image.mpr ⟨x.lift hd,mem_univ _,Tone.reduce_lift x hd⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_univ]
    exact (char_count m).trans (mem_Icc.mp hm).2
  exact le_trans (by exact_mod_cast he : (I.card:ℝ) ≤ (⌊F⌋₊:ℝ)^2)
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le hF) _)

def lowLimit (Z : ℝ) := exp (log Z / 20000)

theorem scale (hz : 1 < Z) (h : 40000 ≤ log Z) :
    let W := ⌊lowLimit Z⌋₊
    W < Z ∧ log Z / 40000 ≤ log W ∧ log W ≤ log Z / 20000 := by
  let T := log Z
  have ht : 40000 ≤ T := h
  have hl : exp (T/40000) + 1 ≤ lowLimit Z := by
    have he : 2 ≤ exp (T/40000) := by linarith [add_one_le_exp (T/40000)]
    rw [lowLimit,show log Z/20000 = T/40000+T/40000 by unfold T; ring,exp_add]
    nlinarith
  have hp : 0 < lowLimit Z := exp_pos _
  have hw : exp (T/40000) ≤ (⌊lowLimit Z⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (lowLimit Z)]
  have hn := (exp_pos _).trans_le hw
  refine ⟨(Nat.floor_le hp.le).trans_lt ?_,(le_log_iff_exp_le hn).mpr hw,
    (log_le_iff_le_exp hn).mpr (Nat.floor_le hp.le)⟩
  exact (lt_log_iff_exp_lt (show 0 < Z by linarith)).mp (by linarith)

theorem low_loss (hz : 1 < Z) (h : 40000 ≤ log Z) {W : ℕ} (hs : log W ≤ log Z / 20000) :
    exp (4096*log W) * (lowLimit Z)^4 ≤ 2*Z / log Z := by
  have hp := log_pos hz
  have hh : 0 < Z := by linarith
  rw [lowLimit,← exp_nat_mul,← exp_add,le_div_iff₀ hp]
  calc
    _ ≤ exp (log Z / 4) * (2 * exp (3*log Z / 4)) := by
      apply mul_le_mul _ _ hp.le (exp_pos _).le
      · rw [exp_le_exp]; push_cast; linarith
      · linarith [add_one_le_exp (3*log Z/4)]
    _ = 2*Z := by
      rw [mul_left_comm,← exp_add,show log Z/4+3*log Z/4=log Z by ring,exp_log hh]

theorem low_bias (hz : 1 < Z) (h : 40000 ≤ log Z) (hp : P ⊆ window Z)
    (he : 0 < ε) (hP : ε*Z / log Z ≤ (P.card:ℝ))
    (hI : ∀ x ∈ I, (x.level:ℝ) ≤ lowLimit Z) :
    ∑ x ∈ I, bias P x ^ 2 ≤ 250000 / ε := by
  have hl := log_pos hz
  have hz' : 0 < Z := by linarith
  have ht : 0 < (P.card:ℝ) := lt_of_lt_of_le (by positivity) hP
  let W := ⌊lowLimit Z⌋₊
  obtain ⟨hw,h1,h2⟩ := scale hz h
  have ha : 1 ≤ log W := by change _ ≤ log W at h1; linarith
  have hw' : 0 < W := by
    by_contra! hx
    norm_num [Nat.eq_zero_of_le_zero hx] at ha
  let R := ⌊2*Z⌋₊+1
  obtain ⟨D⟩ := majorant R hw' ha
  have hr : (R:ℝ) ≤ 3*Z := by unfold R; push_cast; linarith [Nat.floor_le (show 0 ≤ 2*Z by positivity)]
  have hpt (p) (hh : p ∈ P) : p.Prime ∧ W < p ∧ p < R := by
    obtain ⟨h0,hh1,hh2⟩ := inWindow (hp hh)
    exact ⟨h0,by exact_mod_cast hw.trans_le hh1,Nat.lt_succ_of_le (Nat.le_floor hh2)⟩
  have h0 : 0 < log W := by linarith
  have hlow : 1 ≤ lowLimit Z := one_le_exp (by positivity)
  have hcount := tone_count (zero_le_one.trans hlow) hI
  have hc := low_loss hz h h2
  have H : exp (4096 * log W) ≤ 2*Z/log Z :=
    le_trans (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hlow)) hc
  have Hb : (I.card:ℝ) * (exp (4096*log W) * lowLimit Z ^ 2) ≤ 2*Z/log Z := by
    refine le_trans (mul_le_mul_of_nonneg_right hcount (by unfold lowLimit; positivity)) ?_
    exact le_trans (le_of_eq (by ring)) hc
  refine (D.prime_bessel (exp_pos _).le hI (card_pos.mp (by exact_mod_cast ht)) hpt
    (by positivity)).trans ?_
  rw [div_le_iff₀ ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hP (by positivity))
  have hi : 2*(R:ℝ)/log W ≤ 240000*Z/log Z := by
    rw [div_le_div_iff₀ h0 hl]
    nlinarith [mul_le_mul_of_nonneg_right hr hl.le,
      mul_le_mul_of_nonneg_left h1 hz'.le]
  rw [show 250000/ε*(ε*Z/log Z) = 250000*Z/log Z by field_simp]
  linarith [show 250000*Z/log Z = 240000*Z/log Z + 5000*(2*Z/log Z) by ring,
    show 0 ≤ 2*Z/log Z by positivity]

end PowerClasses
