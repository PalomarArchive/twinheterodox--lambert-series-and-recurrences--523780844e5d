module

public import FormPrimes.Power.LastDigits

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Real Draws

variable {P E : Finset ℕ} {n d e t Q h k l a D : ℕ} {F Z B σ C : ℝ}

def errorPart (e t : ℕ) := e / e.gcd t

theorem errorPart_dvd (e t : ℕ) : errorPart e t ∣ e := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

theorem errorPart_pos (he : 0 < e) (t : ℕ) : 0 < errorPart e t :=
  Nat.pos_of_dvd_of_pos (errorPart_dvd ..) he

theorem errorPart_part (he : 0 < e) (h : e ∣ t*n) : errorPart e t ∣ n := by
  have hp := Nat.gcd_pos_of_pos_left t he
  have hc := Nat.coprime_div_gcd_div_gcd hp
  apply hc.dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hp).mp
  rwa [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

theorem RowPoly.reduce_error (Y : RowPoly D) (he : 0 < e)
    (ha : ∃ s, Y.lead = t*s ∧ e.Coprime s) (hn : e ∣ (Y.value n).natAbs) :
    errorPart e t ∣ Y.trimmed n := by
  obtain ⟨s,hs,hg⟩ := ha
  apply errorPart_part he
  apply hg.dvd_of_dvd_mul_left
  rw [mul_left_comm,← mul_assoc,← hs]
  rw [← Y.factor n] at hn
  exact hn.trans (mul_dvd_mul Y.content_dvd dvd_rfl)

theorem medium_error {ι : Type} {T : Finset ι} {y : ι → ℕ}
    (u : Law T y Q F B) (Y : RowPoly D) (hD : 0 < D) (hb : 0 ≤ B)
    (hc : ∀ n : ℕ, 0 < n → Sieve.weight (4*D) n ≤ C*(n:ℝ)^(1/4:ℝ))
    (hs : C*B ≤ σ*√a) (hs' : 0 ≤ σ) (ha : 0 < a) (hd : a ≤ d) (hf : (d:ℝ) ≤ F)
    (hq : d.Coprime Q) (hy : ∀ v ∈ T, (y v).Coprime d) :
    ((T.filter fun v => d ∣ Y.trimmed (y v)).card:ℝ) ≤ σ*T.card := by
  have h0 := ha.trans_le hd
  have : NeZero d := ⟨h0.ne'⟩
  have he := u.powers hq hf hD (Y.target d).choose hb (hc _ h0)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (he.trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (hs.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hd)) hs')))
      (Nat.cast_nonneg _)))
  intro v hv
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h₁,mem_filter.mpr ⟨mem_univ _,(ZMod.isUnit_iff_coprime _ _).mpr
    (hy v h₁),(Y.target _).choose_spec _ h₂⟩⟩

theorem high_error (hp : P ⊆ window Z) (hz : 1 < Z) (hpos : P.Nonempty)
    (hl : l ≤ k) (hw : (2*Z)^l < (d:ℝ)) (hq : ∀ q ∈ P, q.Coprime d)
    (hD : 0 < D) (pp : d.Prime) (Y : RowPoly D)
    (hc : (P.card:ℝ)^k ≤ 2*Q.totient*(slice P k Q h).card)
    (hs : 2*(D:ℝ)*↑(l^l:ℕ)*(2*Q.totient) ≤ σ*(P.card:ℝ)^l) :
    (((slice P k Q h).filter fun v => d ∣ Y.trimmed (result v)).card:ℝ) ≤
      σ*(slice P k Q h).card := by
  have he := large_prime hp hz hl hw hq hD pp Y
  have h1 := card_pos.mpr hpos
  refine le_trans (Nat.cast_le.mpr ((card_le_card
    (filter_subset_filter _ (subset_univ (slice P k Q h)))).trans he)) ?_
  push_cast
  apply (mul_le_mul_iff_left₀ (show 0 < (P.card:ℝ)^l by positivity)).mp
  calc
    _ = 2*(D:ℝ)*↑(l^l:ℕ)*(P.card:ℝ)^k := by
      nth_rw 2 [← Nat.sub_add_cancel hl]
      push_cast
      rw [pow_add];ring
    _ ≤ 2*(D:ℝ)*↑(l^l:ℕ)*(2*Q.totient*(slice P k Q h).card) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq (by ring)

end PowerClasses
