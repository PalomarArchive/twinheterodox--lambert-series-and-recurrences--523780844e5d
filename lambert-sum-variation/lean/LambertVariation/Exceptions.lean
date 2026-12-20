module

public import LambertVariation.Deficit

@[expose] public section
noncomputable section
namespace LambertVariation.Ladder
open Finset Real Filter Walk Congruence
open scoped Classical

variable {L : Ladder} {i K w : ℕ} {f : ℕ → ℤ}

theorem indices (S : Finset ℕ) (hs : K ≤ S.card) (hk : 0 < K) :
    ∃ q : ℕ → ℕ, (∀ j ∈ Icc 1 K, q j ∈ S) ∧
      ∀ j ∈ Icc 1 K, ∀ k ∈ Icc 1 K, j ≠ k → q j ≠ q k := by
  let g (j : ℕ) : Fin S.card := ⟨min (j-1) (S.card-1),by omega⟩
  refine ⟨fun j => S.orderEmbOfFin rfl (g j),fun j _ => orderEmbOfFin_mem ..,?_⟩
  intro j hj k hk' hn he
  have ht := congrArg Fin.val ((S.orderEmbOfFin rfl).injective he)
  simp only [g] at ht
  rw [mem_Icc] at hj hk'
  omega

theorem faults (hk : 0 < K) (hi : w+1+K ≤ i)
    (h : ¬ variationAt f i (exp (L.total i)) (exp (L.z i))) :
    Nonempty (Faults L i K w f) := by
  let X := exp (L.total i)
  let u := exp (L.z i)
  have hu : 1 ≤ u := one_le_exp_iff.mpr (by linarith [L.pos i])
  by_cases ht : regular f 1 X u
  · let S := (Icc (w+1) ⌊u⌋₊).filter fun p =>
      p.Prime ∧ ¬ (u ≤ ((altered f p X).card:ℝ) ∧ regular f p X u)
    have hs : K ≤ S.card := by
      by_contra hn
      apply h
      refine ⟨ht,S ∪ range (w+1),(card_union_le ..).trans (by rw [card_range];omega),?_⟩
      intro p hp hp' he
      have hw : p ∉ range (w+1) := fun h' => he (mem_union_right _ h')
      rw [mem_range] at hw
      by_contra hm
      exact he (mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr
        ⟨by omega,Nat.le_floor hp'⟩,hp,hm⟩))
    obtain ⟨q,hq,hinj⟩ := indices S hs hk
    have hm := fun j hj => mem_filter.mp (hq j hj)
    apply assemble q
    · intro j hj
      obtain ⟨ha,hp,hb⟩ := hm j hj
      refine ⟨.inr hp,(Nat.cast_le.mpr (mem_Icc.mp ha).2).trans
        (Nat.floor_le (zero_le_one.trans hu)),?_,extract hu hp hb⟩
      intro r hr hd
      rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hd]
      exact (mem_Icc.mp ha).1
    intro j hj k hk' hn
    exact (Nat.coprime_primes (hm j hj).2.1 (hm k hk').2.1).mpr (hinj j hj k hk' hn)
  refine assemble (fun _ => 1) (fun _ _ => ⟨Or.inl rfl,by simpa only [Nat.cast_one] using hu,?_,
    defect_of_shift hu ht⟩) (fun _ _ _ _ _ => Nat.coprime_one_left _)
  exact fun p hp hd => (hp.not_dvd_one hd).elim

def failure (f : ℕ → ℤ) (i : ℕ) (z : ℝ) :=
  1+(i:ℝ)^2 ≤ z ∧ (0 < i →
    ¬ variationAt f i (exp ((i:ℝ)*(i*(i*z)))) (exp z))

theorem choose_failure
    (h : ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, ∀ᶠ X : ℝ in atTop, variationAt f B X (X^δ))
    (i : ℕ) : ∃ z, failure f i z := by
  rcases Nat.eq_zero_or_pos i with h0|hi
  · subst i; exact ⟨1,by simp [failure]⟩
  let r := (i:ℝ)^3
  have hr : 0 < r := by unfold r;positivity
  have hh : ¬ ∀ᶠ X : ℝ in atTop, variationAt f i X (X^r⁻¹) :=
    fun ha => h ⟨r⁻¹,by positivity,i,ha⟩
  rw [eventually_atTop] at hh
  push Not at hh
  obtain ⟨X,hX,hb⟩ := hh (exp (r*(1+(i:ℝ)^2)))
  have hx : 0 < X := (exp_pos _).trans_le hX
  let z := log X / r
  refine ⟨z,(le_div_iff₀ hr).mpr ?_,?_⟩
  · rw [mul_comm]
    exact (le_log_iff_exp_le hx).mpr hX
  have h1 : (i:ℝ)*(i*(i*z))=log X := by
    rw [show (i:ℝ)*(i*(i*z)) = r*z by unfold r;ring]
    exact mul_div_cancel₀ _ hr.ne'
  have h2 : X^r⁻¹ = exp z := by rw [Real.rpow_def_of_pos hx,← div_eq_mul_inv]
  intro _
  rw [h1,exp_log hx,← h2]
  exact hb

theorem many {b : ℕ} (A : Sequence b f) (hr : Mesh.Removal) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, ∀ᶠ X : ℝ in atTop, variationAt f B X (X^δ) := by
  by_contra hh
  choose z hz using choose_failure hh
  let L : Ladder := ⟨z,fun i => (hz i).1⟩
  apply L.no_trials A
  apply L.trials A.hb hr
  intro K w hk
  filter_upwards [eventually_ge_atTop (w+1+K)] with i hi
  exact faults hk hi ((hz i).2 (by omega))

end LambertVariation.Ladder
