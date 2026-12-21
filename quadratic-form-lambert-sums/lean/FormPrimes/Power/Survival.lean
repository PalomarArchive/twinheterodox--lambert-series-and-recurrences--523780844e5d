module

public import FormPrimes.Power.Evaluate

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Modular Real

namespace Modular.Bounds
variable {A : Rules} {S : Finset ℕ} {R : ℝ} {G : Template A S}

theorem cap_norm (H : Bounds G R (vol A S/16)) (h : Fit A S) (i : G.L.I) :
    ‖H.x i‖ ≤ 2*vol A S ∧ ‖H.y i‖ ≤ 2*vol A S := by
  constructor
  · linarith [norm_sub_norm_le (H.x i) (G.w i),H.above i,G.small i,h.vol_pos]
  · linarith [norm_sub_norm_le (H.y i) (G.w i),H.below i,G.small i,h.vol_pos]

end Modular.Bounds
namespace Law
variable {ι : Type} {T : Finset ι} {y : ι → ℕ} {Q : ℕ} {F B : ℝ}
  (u : Law T y Q F B) {A : Rules} {S : Finset ℕ} {R : ℝ} {G : Template A S}

include u

theorem remainder (H : Bounds G R (vol A S/16)) (h : Fit A S)
    (ht : ∀ v ∈ T, (y v).Coprime (packet S)) (hq : (packet S).Coprime Q)
    (hp : ∀ p ∈ S, 8*B ≤ (p:ℝ)^(1/4:ℝ)) (hb : 0 < B) (hr : R ≤ F) :
    ‖(↑(∑ v ∈ T, H.l (y v)):ℂ) - T.card * H.y G.L.main‖ ≤ vol A S/4 * T.card := by
  have hv := h.vol_pos
  let w (a : Tone) := vol A S/(4*B) / (a.level:ℝ)^(1/4:ℝ)
  have hh (i) (hi : i ∈ univ.erase G.L.main) (he : G.L.coeff H.y i ≠ 0) :
      (G.L.tone i).level.Coprime Q ∧ ((G.L.tone i).level:ℝ) ≤ F ∧
      ‖G.L.coeff H.y i‖ ≤ w (G.L.tone i) := by
    have hn := H.lower.cap i (fun e => he (by simp [Modular.Frame.coeff,e]))
    refine ⟨hq.of_dvd_left (G.L.divides i),hn.trans hr,?_⟩
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd
      (fun e => (mem_erase.mp hi).1 (G.L.only e))
    have hm := hp p ((packet_dvd h.primes pp).mp (pd.trans (G.L.divides i)))
    have hl : (0:ℝ) < (G.L.tone i).level := by exact_mod_cast (G.L.tone i).pos
    have hx := hm.trans (rpow_le_rpow (by positivity)
      (show (p:ℝ) ≤ (G.L.tone i).level by exact_mod_cast Nat.le_of_dvd (G.L.tone i).pos pd)
      (by norm_num))
    rw [Modular.Frame.coeff_norm]
    refine (div_le_div_of_nonneg_right (H.cap_norm h i).2 (sqrt_nonneg _)).trans ?_
    unfold w
    rw [sqrt_eq_rpow,show (1/2:ℝ)=1/4+1/4 by norm_num,rpow_add hl,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by field_simp;linarith [mul_le_mul_of_nonneg_left hx hv.le])
      (by positivity)
  obtain ⟨I,hI,hc⟩ := u.integrate _ G.L.tone (G.L.coeff H.y) w G.L.inj
    (fun _ => by unfold w; positivity) hh
  have he : (↑(∑ v ∈ T, H.l (y v)):ℂ) - T.card * H.y G.L.main =
      ∑ v ∈ T, ∑ i ∈ univ.erase G.L.main, G.L.coeff H.y i * (G.L.tone i).atNat (y v) := by
    rw [Complex.ofReal_sum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    exact sum_congr rfl fun v hv => H.lower.remainder _ (ht v hv)
  rw [he]
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc
    _ = vol A S/(4*B) * ∑ a ∈ I, u.bound a / (a.level:ℝ)^(1/4:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by unfold w; ring
    _ ≤ vol A S/(4*B)*B := mul_le_mul_of_nonneg_left (u.total _ hI) (by positivity)
    _ = _ := by field_simp

theorem survival (hw : Works A S R (vol A S/16)) (h : Fit A S)
    (ht : ∀ v ∈ T, (y v).Coprime (packet S)) (hq : (packet S).Coprime Q)
    (hp : ∀ p ∈ S, 8*B ≤ (p:ℝ)^(1/4:ℝ)) (hb : 0 < B) (hr : R ≤ F) :
    vol A S / 2 * T.card ≤ ∑ v ∈ T, allow A S (y v) := by
  obtain ⟨G,⟨H⟩⟩ := hw
  have hh := u.remainder H h ht hq hp hb hr
  have ha := H.below G.L.main
  rw [G.mean] at ha
  have hd := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) T.card)
  nth_rw 1 [← Complex.norm_natCast,← norm_mul,mul_sub] at hd
  have hq' := (dist_triangle (↑(∑ v ∈ T, H.l (y v)):ℂ) (T.card * H.y G.L.main)
    (T.card * (vol A S:ℂ)))
  simp only [dist_eq_norm] at hq'
  replace hq' := hq'.trans (add_le_add hh hd)
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hq'
  refine le_trans ?_ (sum_le_sum fun v _ => H.low (y v))
  linarith [(abs_le.mp hq').1,mul_nonneg h.vol_pos.le (Nat.cast_nonneg (α:=ℝ) T.card)]

end Law

end PowerClasses
