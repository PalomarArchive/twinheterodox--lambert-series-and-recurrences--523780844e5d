module

public import ReciprocalMass.Support
public import ReciprocalMass.BlockMass

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical Topology

/-- The primes in the cofactor must all exceed Z. -/
def eligible (Z H : ℝ) (d : ℕ) : Prop :=
  ∃ h v : ℕ, d = h*v ∧ 0 < h ∧ (h:ℝ) ≤ H ∧ 1 < v ∧
    ∀ p : ℕ, p.Prime → p ∣ v → Z < p

def cutoff (x : ℝ) := (log x)^2

def restricted (A : ℕ → Prop) (C x : ℝ) : ℝ :=
  mass (fun d => A d ∧ eligible (cutoff x) (C * log (T x)^3) d) x

def LocalLower (A : ℕ → Prop) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
    δ * T x / log (T x) ≤ restricted A C x

theorem cutoff_grows : Tendsto cutoff atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_atTop

theorem negligible (k : ℕ) (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, C * log t ^ k < δ * t := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_log_atTop).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hd),eventually_gt_atTop 0] with t ht hp
  change C * (log t ^ k * exp (-log t)) < δ at ht
  rwa [exp_neg,exp_log hp,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ hp] at ht

theorem cutoff_large (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * log (T x)^3 < cutoff x := by
  filter_upwards [large_T.eventually (negligible 3 C zero_lt_one),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x h hl
  rw [one_mul] at h
  exact h.trans_le ((log_le_self (by linarith : 0 ≤ log x)).trans (le_self_pow₀ hl (by decide)))

theorem harmonic_cap {A : ℕ → Prop} {x y : ℝ} (hy : 1 ≤ y)
    (h : ∀ d ∈ through A x, (d:ℝ) ≤ y) : mass A x ≤ 1 + log y := by
  apply le_trans _ (harmonic_floor_le_one_add_log y hy)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast, mass, one_div]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro d hd
  exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,Nat.le_floor (h d hd)⟩

theorem block_cap {d j m : ℕ} {x H : ℝ}
    (hd : (d:ℝ) ≤ x) (hj : 0 < j) (hm : 0 < m) (ha : logBlocks m)
    (he : d = j*m) (hr : eligible (cutoff x) H d) :
    (d:ℝ) ≤ (j:ℝ) * exp (H+1) := by
  obtain ⟨k,hk,hkm,hlo,hhi⟩ := ha
  obtain ⟨h,v,hdv,hh,hhH,_,hv⟩ := hr
  have hmx : (m:ℝ) ≤ x := (show (m:ℝ) ≤ d by
    rw [he]; exact_mod_cast Nat.le_mul_of_pos_left m hj).trans hd
  have hl := hlo.trans (log_le_log (by positivity) hmx)
  have hk' : (k:ℝ) ≤ cutoff x := hl.trans (le_self_pow₀
    (le_trans (by exact_mod_cast (show 1 ≤ k by omega)) hl) (by decide))
  have hcv : k.Coprime v := by
    refine Nat.coprime_of_dvd fun p hp hpk hpv => ?_
    exact (not_le_of_gt (hv p hp hpv)) ((show (p:ℝ) ≤ k by
      exact_mod_cast Nat.le_of_dvd (by omega : 0 < k) hpk).trans hk')
  have hkh := hcv.dvd_of_dvd_mul_right (m := h) (by
    rw [← hdv,he]; exact dvd_mul_of_dvd_right hkm _)
  have hkH : (k:ℝ) ≤ H :=
    (show (k:ℝ) ≤ h by exact_mod_cast Nat.le_of_dvd hh hkh).trans hhH
  rw [he,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (by positivity)).mp
    (hhi.le.trans (by linarith))) (by positivity)

theorem local_excludes {A B : ℕ → Prop} {S : Finset ℕ}
    (hp : ∀ j ∈ S, 0 < j) (ha : ∀ d, A d → logBlocks d)
    (hb : ∀ d, 0 < d → B d → ∃ j ∈ S, ∃ m : ℕ, 0 < m ∧ A m ∧ d = j*m) :
    ¬ LocalLower B := by
  rintro ⟨C,δ,hC,hd,h⟩
  let R : ℝ := (↑(S.sup id) : ℝ) + 1
  have hr : 1 ≤ R := by unfold R; simp
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨x,hx,hl,ht,hx0⟩ := (h.and
    ((large_T.eventually (negligible 4 (2+log R+C) hd)).and
      (((tendsto_log_atTop.comp large_T).eventually (eventually_ge_atTop 1)).and
        (eventually_ge_atTop 0)))).exists
  change 1 ≤ log (T x) at ht
  let H := C * log (T x)^3
  have hH : 0 ≤ H := by unfold H; have := zero_lt_one.trans_le ht; positivity
  have hcap : restricted B C x ≤ 1 + log (R * exp (H+1)) := by
    apply harmonic_cap (one_le_mul_of_one_le_of_one_le hr (one_le_exp (by linarith)))
    intro d hd
    obtain ⟨hd0,hdx,hdB,he⟩ := (mem_through hx0).mp hd
    obtain ⟨j,hj,m,hm,hmA,he'⟩ := hb d hd0 hdB
    refine (block_cap hdx (hp j hj) hm (ha m hmA) he' he).trans ?_
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have hj' : j ≤ S.sup id := le_sup (f := id) hj
    exact le_add_of_le_of_nonneg (by exact_mod_cast hj') zero_le_one
  rw [log_mul hr'.ne' (exp_pos _).ne', log_exp] at hcap
  have hupper : 1 + (log R + (H+1)) ≤ (2+log R+C)*log (T x)^3 := by
    unfold H
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := 3))
      (show 0 ≤ 2 + log R by linarith [log_nonneg hr])]
  have hc := (div_le_iff₀ (by linarith : 0 < log (T x))).mp (hx.trans (hcap.trans hupper))
  exact (not_le.mpr hl) (by rwa [pow_succ,← mul_assoc])

def Polynomial (A : ℕ → Prop) : Prop :=
  ∃ k : ℕ, ∀ᶠ x in atTop, mass A x ≤ T x ^ k

theorem block_poly {A B : ℕ → Prop} {S : Finset ℕ}
    (hp : ∀ j ∈ S, 0 < j) (ha : ∀ d, A d → logBlocks d)
    (hb : ∀ d, 0 < d → B d → ∃ j ∈ S, ∃ m : ℕ, 0 < m ∧ A m ∧ d = j*m) :
    Polynomial B := by
  let D := ∑ j ∈ S, (1:ℝ) / j
  have hD : 0 ≤ D := sum_nonneg fun _ _ => by positivity
  refine ⟨2,?_⟩
  filter_upwards [block_mass, large_T.eventually (eventually_ge_atTop (2*D)),
    large_T.eventually (eventually_ge_atTop 10),eventually_ge_atTop 0] with x hx h₁ h₂ hx0
  have he : mass logBlocks x - T x ≤ 10 := (abs_le.mp hx).2
  calc
    _ ≤ D * mass A x := dilated_mass hx0 hp hb
    _ ≤ D * (2*T x) := mul_le_mul_of_nonneg_left
      ((mass_mono ha le_rfl).trans (by linarith)) hD
    _ ≤ T x ^ 2 := by nlinarith

theorem independent_of_local {b : ℕ} (hb : 2 ≤ b)
    (main : ∀ a : ℕ → ℤ, Bounded a → Unbounded (support a) →
      (∃ q : ℚ, value b a = q) → Polynomial (support a) → LocalLower (support a))
    (A : ℕ → Prop) (hun : Unbounded A) (ha : ∀ d, A d → logBlocks d)
    (S : Finset ℕ) (hs : S.Nonempty) (c : ℕ → ℚ)
    (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) : Irrational (combination b A S c) := by
  rintro ⟨q,hq⟩
  have hp : ∀ j ∈ S, 0 < j := fun j hj => (hc j hj).1
  obtain ⟨a,hb',hq',he⟩ := rational_clear hb hp ⟨q,hq.symm⟩
  have hB := fun d hd h => covers hp hd ((he d).mp h)
  apply local_excludes hp ha hB
  apply main a hb' _ hq' (block_poly hp ha hB)
  intro N
  have h0 : ¬ A 0 := fun h => (by decide : ¬ 1 < (0:ℕ)) (composite _ (ha _ h)).1
  obtain ⟨n,hn,hne⟩ := blocks A h0 hun (fun d h => Or.inl (ha d h)) S hs c hc N
  exact ⟨n,hn,(he n).mpr hne⟩

end ReciprocalMass
