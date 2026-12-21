module

public import FormPrimes.Power.LocalTest

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Modular UnitsPower
namespace Law
variable {ι : Type} {T : Finset ι} {y : ι → ℕ} {Q d D : ℕ} {F B : ℝ}
  (u : Law T y Q F B) {A : Rules} {S : Finset ℕ} {R : ℝ} {G : Template A S} [NeZero d]

theorem twist (χ : DC d) (x : Tone) (hd : d.Coprime x.level) (hc : (d*x.level).Coprime Q)
    (hf : ((d*x.level:ℕ):ℝ) ≤ F) :
    ‖∑ v ∈ T, χ (y v) * x.atNat (y v)‖ ≤
      u.bound ((Tone.reduce χ).join x (hd.of_dvd_left (DirichletCharacter.conductor_dvd_level χ))) *
        T.card := by
  have : NeZero x.level := ⟨x.pos.ne'⟩
  have h := u.eval (d*x.level) hc hf (Tone.tensor χ x.χ)
  have he : Tone.reduce x.χ = x := by
    have hh : x.lift (dvd_refl x.level) = x.χ := by simp [Tone.lift]
    rw [← hh,Tone.reduce_lift]
  rw [Tone.tensor_reduce _ _ hd] at h
  have e : ∀ (b : Tone) (g : (Tone.reduce χ).level.Coprime b.level),
      b = x → Tone.join (Tone.reduce χ) b g =
        (Tone.reduce χ).join x (hd.of_dvd_left (DirichletCharacter.conductor_dvd_level χ)) :=
    by rintro _ _ rfl; rfl
  rw [e _ _ he] at h
  simpa only [Tone.tensor,Tone.apply_pair,Tone.atNat] using h

theorem mixed (H : Bounds G R (vol A S/16)) (h : Fit A S) (hD : 0 < D) (a : ZMod d)
    (ht : ∀ v ∈ T, (y v).Coprime (packet S)) (hq : (packet S).Coprime Q)
    (hg : d.Coprime Q) (hd : d.Coprime (packet S)) (hr : d*R ≤ F) :
    ∃ I : Finset Tone, (∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ F) ∧
      ∑ v ∈ T, mark ((y v:ZMod d) ∈ fiber D a) * allow A S (y v) ≤
      (∑ x ∈ I, Sieve.weight (4*D) d / d * (2*vol A S) * toll d x.level * u.bound x) *
        T.card := by
  let K := DC d × G.L.I
  have hg' (χ : DC d) : (Tone.reduce χ).level.Coprime (packet S) :=
    hd.of_dvd_left (DirichletCharacter.conductor_dvd_level χ)
  let x (i : K) := (Tone.reduce i.1).join (G.L.tone i.2)
    ((hg' i.1).of_dvd_right (G.L.divides _))
  let z (i : K) (n : ℕ) := i.1 n * (G.L.tone i.2).atNat n
  let c (i : K) := localC (fiber D a) i.1 * G.L.coeff H.x i.2
  let w (b : Tone) := Sieve.weight (4*D) d / d * (2*vol A S) * toll d b.level
  have hv := h.vol_pos
  have hw : ∀ b, 0 ≤ w b := fun b =>
    mul_nonneg (by unfold Sieve.weight; positivity) (toll_nn ..)
  have hx : Function.Injective x := by
    intro i j he
    have hh := Tone.join_inj (hg' i.1) (hg' j.1) (G.L.divides i.2) (G.L.divides j.2) he
    exact Prod.ext (Tone.reduce_inj hh.1) (G.L.inj hh.2)
  have hh (i : K) (_ : i ∈ univ) (hi : c i ≠ 0) :
      (x i).level.Coprime Q ∧ ((x i).level:ℝ) ≤ F ∧
      ‖c i‖ ≤ w (x i) ∧ ‖∑ v ∈ T, z i (y v)‖ ≤ u.bound (x i) * T.card := by
    obtain ⟨χ,j⟩ := i
    have hc := H.upper.cap j (fun e => hi (by simp [c,Modular.Frame.coeff,e]))
    have hu : (d*(G.L.tone j).level).Coprime Q :=
      Nat.coprime_mul_iff_left.mpr ⟨hg,hq.of_dvd_left (G.L.divides j)⟩
    have hf : ((d*(G.L.tone j).level:ℕ):ℝ) ≤ F := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)).trans hr
    have hh' : (Tone.reduce χ).level ∣ d := DirichletCharacter.conductor_dvd_level χ
    have hv' := mul_dvd_mul hh' (dvd_refl (G.L.tone j).level)
    have hm := Nat.le_of_dvd (Nat.mul_pos (NeZero.pos d) (G.L.tone j).pos) hv'
    refine ⟨hu.of_dvd_left hv',le_trans (Nat.cast_le.mpr hm) hf,?_,
      u.twist χ _ (hd.of_dvd_right (G.L.divides j)) hu hf⟩
    change ‖localC (fiber D a) χ * G.L.coeff H.x j‖ ≤ _
    rw [norm_mul,Modular.Frame.coeff_norm]
    refine (mul_le_mul (localC_bound hD a χ)
      (div_le_div_of_nonneg_right (H.cap_norm h j).1 (Real.sqrt_nonneg _))
      (by positivity) (by unfold Sieve.weight; positivity)).trans ?_
    rw [← mul_div_assoc,← mul_one_div]
    exact mul_le_mul_of_nonneg_left (toll_ge hh' (Tone.reduce χ).pos (G.L.tone j).pos)
      (by unfold Sieve.weight;positivity)
  obtain ⟨I,hI,hc⟩ := u.estimate univ x z c w hx hw hh
  refine ⟨I,hI,?_⟩
  have he (v) (hv : v ∈ T) :
      ((mark ((y v:ZMod d) ∈ fiber D a) * H.u (y v):ℝ):ℂ) = ∑ i, c i * z i (y v) := by
    rw [Complex.ofReal_mul,localC_eval _ (fun _ ha => (mem_filter.mp ha).2.1),
      H.upper.expression _ (ht v hv),Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun χ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by simp only [c,z];ring
  rw [← sum_congr rfl he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at hc
  exact (sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (H.high (y v)) (mark_nn _))).trans
    ((le_abs_self _).trans hc)

end Law

end PowerClasses
