module

public import ReciprocalMass.Endpoint

@[expose] public section
noncomputable section
namespace ReciprocalMass.Scale
open Finset Real Filter
open scoped Classical Topology

/-- One budget for the endpoint argument. -/
structure Budget where
  S : Finset ℕ
  f : ℕ → ℝ
  w : ℕ → ℝ
  L : ℝ
  positive : 0 < L
  nonneg : ∀ d ∈ S, 0 ≤ w d

def Budget.small (A : Budget) (t : ℝ) :=
  ∑ i ∈ A.S, A.w i ≤ A.L * (t/16)

def Budget.good (A : Budget) (u : ℝ) :=
  ∀ y ≤ u, strip A.S A.f A.w y u ≤ A.L * (u-y)

theorem Budget.divide {A : Budget} {t : ℝ} (h : A.small t) :
    ∑ i ∈ A.S, A.w i / A.L ≤ t/16 := by
  rw [← sum_div,div_le_iff₀ A.positive,mul_comm]
  exact h

theorem Budget.nn (A : Budget) (i : ℕ) (hi : i ∈ A.S) :
    0 ≤ A.w i / A.L := div_nonneg (A.nonneg i hi) A.positive.le

theorem simultaneous (A B C : Budget) {t : ℝ} (ht : 0 ≤ t)
    (ha : A.small t) (hb : B.small t) (hc : C.small t) :
    ∃ u, t/2 ≤ u ∧ u ≤ t ∧ A.good u ∧ B.good u ∧ C.good u := by
  let S := A.S.disjSum (B.S.disjSum C.S)
  let f := Sum.elim A.f (Sum.elim B.f C.f)
  let w := Sum.elim (fun i => A.w i / A.L)
    (Sum.elim (fun i => B.w i / B.L) (fun i => C.w i / C.L))
  have hw : ∀ i ∈ S, 0 ≤ w i := by
    rintro (i|i|i) hi
    · exact A.nn _ (by simpa [S] using hi)
    · exact B.nn _ (by simpa [S] using hi)
    · exact C.nn _ (by simpa [S] using hi)
  have hs : ∑ i ∈ S, w i ≤ t/4 := by
    simp only [S,w,sum_disjSum,Sum.elim_inl,Sum.elim_inr]
    linarith [Budget.divide ha,Budget.divide hb,Budget.divide hc]
  obtain ⟨u,hu,hut,h⟩ := endpoint S f w hw hs
  have hall (y) (hy : y ≤ u) := h y hy
  unfold S f w at hall
  simp only [strip_sum] at hall
  refine ⟨u,hu,hut,?_,?_,?_⟩ <;> intro y hy
  · rw [mul_comm,← div_le_iff₀ A.positive,← strip_div]
    exact le_trans (le_add_of_nonneg_right
      (add_nonneg (strip_nn B.S B.f _ B.nn y u) (strip_nn C.S C.f _ C.nn y u))) (hall y hy)
  · rw [mul_comm,← div_le_iff₀ B.positive,← strip_div]
    exact le_trans (le_trans (le_add_of_nonneg_right (strip_nn C.S C.f _ C.nn y u))
      (le_add_of_nonneg_left (strip_nn A.S A.f _ A.nn y u))) (hall y hy)
  · rw [mul_comm,← div_le_iff₀ C.positive,← strip_div]
    exact le_trans (le_trans (le_add_of_nonneg_left (strip_nn B.S B.f _ B.nn y u))
      (le_add_of_nonneg_left (strip_nn A.S A.f _ A.nn y u))) (hall y hy)

def radius (u : ℝ) := exp (exp u)
def axis (d : ℕ) := T d
def unitMass (d : ℕ) : ℝ := 1 / d

theorem radius_gt (u : ℝ) : 1 < radius u := one_lt_exp_iff.mpr (exp_pos _)
theorem radius_mono {u v : ℝ} (h : u ≤ v) : radius u ≤ radius v :=
  exp_le_exp.mpr (exp_le_exp.mpr h)

theorem axis_lt {d : ℕ} (hd : 1 < d) (u : ℝ) : axis d < u ↔ (d:ℝ) < radius u := by
  have hp : (1:ℝ) < d := by exact_mod_cast hd
  rw [axis,T,radius,log_lt_iff_lt_exp (log_pos hp),log_lt_iff_lt_exp (zero_lt_one.trans hp)]

def Zone (S : Finset ℕ) (w : ℕ → ℝ) (L u : ℝ) : Prop :=
  ∀ y ≤ u, ∑ d ∈ S, (if radius y ≤ d ∧ (d:ℝ) < radius u then w d else 0) ≤ L * (u-y)

theorem zone_of_good {S : Finset ℕ} {w : ℕ → ℝ} {L u B : ℝ}
    (hp : 0 < L) (hn : ∀ i ∈ S, 0 ≤ w i)
    (hg : Budget.good ⟨S,fun d => axis d+B,w,L,hp,hn⟩ u) : Zone S w L (u-B) := by
  intro y hy
  have hh : strip S (fun d => axis d+B) w (y+B) u ≤ L * (u-(y+B)) :=
    hg _ (by linarith)
  rw [strip_shift,add_sub_cancel_right,show u-(y+B) = u-B-y by ring] at hh
  refine le_trans (sum_le_sum ?_) hh
  intro d hd
  split
  next he =>
    have hd' : 1 < d := by exact_mod_cast (radius_gt _).trans_le he.1
    have hx := (axis_lt hd' (u-B)).mpr he.2
    have hl : y ≤ axis d := le_of_not_gt (fun h => (not_lt.mpr he.1) ((axis_lt hd' _).mp h))
    exact (ite_eq_left ⟨hl,hx⟩).symm.le
  split
  · exact hn d hd
  · exact le_rfl

theorem zones {t R₀ R E : ℝ} (ht : 0 < t) (h₀ : 0 < R₀) (h : 0 < R)
    (he : 0 < E) (S U : Finset ℕ) (w : ℕ → ℝ) (B : ℝ) (hw : ∀ d ∈ U, 0 ≤ w d)
    (hS : ∑ d ∈ S, unitMass d ≤ R₀) (hU : ∑ d ∈ U, unitMass d ≤ R)
    (hw' : ∑ d ∈ U, w d ≤ E) :
    ∃ u, t/2 ≤ u ∧ u ≤ t ∧ Zone S unitMass (16*R₀/t) u ∧
      Zone U unitMass (16*R/t) u ∧ Zone U w (16*E/t) (u-B) := by
  have nn (d : ℕ) : 0 ≤ unitMass d := by unfold unitMass; positivity
  have heq (F : ℝ) : 16*F/t * (t/16) = F := by field_simp
  let A₀ : Budget := ⟨S,fun d => axis d+0,unitMass,16*R₀/t,by positivity,fun d _ => nn d⟩
  let A : Budget := ⟨U,fun d => axis d+0,unitMass,16*R/t,by positivity,fun d _ => nn d⟩
  let D : Budget := ⟨U,fun d => axis d+B,w,16*E/t,by positivity,hw⟩
  obtain ⟨u,hu,hut,h₁,h₂,h₃⟩ := simultaneous A₀ A D ht.le
    (by simpa only [A₀,Budget.small,heq] using hS)
    (by simpa only [A,Budget.small,heq] using hU)
    (by simpa only [D,Budget.small,heq] using hw')
  refine ⟨u,hu,hut,?_,?_,zone_of_good D.positive hw h₃⟩
  · simpa only [sub_zero] using zone_of_good (B := 0) A₀.positive A₀.nonneg h₁
  · simpa only [sub_zero] using zone_of_good (B := 0) A.positive A.nonneg h₂

end ReciprocalMass.Scale
