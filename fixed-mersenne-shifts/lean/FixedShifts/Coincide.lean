module
public import FixedShifts.Period

@[expose] public section
noncomputable section
namespace FixedShifts.Screen.Family
open Filter Topology Words MeasureTheory

theorem avoid (r : ℝ) : ∃ v : ℝ, 1 < v ∧ v < 2 ∧ ¬site v r := by
  let f : ℕ × ℕ → ℝ := fun p => r*(p.1+1)/2^p.2
  by_contra! h
  have sub : Set.Ioo (1:ℝ) 2 ⊆ Set.range f := by
    intro v hv
    obtain ⟨a,l,hr⟩ := h v hv.1 hv.2
    refine ⟨(a,l),?_⟩
    change r*(↑a+1)/2^l = v
    rw [hr]
    field_simp
  have hu := measure_mono (μ:=volume) sub
  rw [(Set.countable_range f).measure_zero volume,Real.volume_Ioo] at hu
  norm_num at hu

theorem home (v : ℝ) : site v v := ⟨0,0,by norm_num⟩
variable {q : ℚ} (G : Family (q:ℝ)) {v z : ℝ}

theorem after (hv : 1 < v) (ht : v < 2) (hs : site v z) (hz : G.rho < z) (j : ℕ) :
    ∀ᶠ R in G.f, R.m+j < R.point v z :=
  G.margin G.proportion (G.points hv ht hs) hz j

theorem apex (hv : 1 < v) (ht : v < 2)
    (hir : Irrational (∑' a, weight ordinary a)) :
    0 < score (G.word v) v ∧ score (G.word v) v < beta := by
  have hv' : G.rho < v := G.range.2.trans_lt hv
  have h₁ := (G.nets hv ht (home v) ht).mul_const (2*q.den:ℝ)
  have h₂ := G.margin (G.relative 1) (G.points hv ht (home v)) (by simpa using hv) 0
  have hi : ∀ᶠ R in G.f, ∃ k : ℤ, R.net (R.point v v)*(2*q.den:ℝ) = k := by
    filter_upwards [G.sampled hv ht (home v) ht 2,G.after hv ht (home v) hv' 0] with R ht' hm
    exact multiple R ht'.1 (by omega)
  obtain ⟨⟨k,hk⟩,he⟩ := integer_limit h₁ hi
  have hd := q.den_pos
  constructor
  · obtain ⟨R,hR,hS,hT⟩ := (he.and (h₂.and (G.sampled hv ht (home v) ht 2))).exists
    have hh := R.strict hT.1 (by omega) hT.2.le
    exact (mul_right_cancel₀ (by positivity : (2*q.den:ℝ) ≠ 0) hR) ▸ hh
  · have hb := high_cap (G.word v) v (G.above_one v v hv.le)
    refine lt_of_le_of_ne hb fun h => ?_
    rw [h,beta] at hk
    apply hir
    refine ⟨(k:ℚ)/(2*q.den)+1,?_⟩
    push_cast
    rw [← hk]
    field_simp
    ring

theorem congruent (hv : 1 < v) (ht : v < 2) (hs : site v z) (hz : z < 2)
    (hr : G.rho < z) :
    ∃ k : ℤ, score (G.word v) z - score (G.word v) v = k := by
  obtain ⟨a,p,hp,h⟩ := power_repeat q.den q.den_pos
  have hv' : G.rho < v := G.range.2.trans_lt hv
  refine (integer_limit ((G.nets hv ht hs hz).sub (G.nets hv ht (home v) ht)) ?_).1
  filter_upwards [G.sampled hv ht (home v) ht 0,G.sampled hv ht hs hz 0,
    G.positioned hv ht (home v) hp,G.positioned hv ht hs hp,
    G.after hv ht (home v) hv' a,G.after hv ht hs hr a] with R ht' hz' ha hb hm hm'
  have h₁ := (Nat.modEq_zero_iff_dvd.mpr ha.2.1).trans (Nat.modEq_zero_iff_dvd.mpr hb.2.1).symm
  exact same R ht'.1 hz'.1 (by omega) (by omega) (h _ _ (by omega) (by omega)
    (Nat.ModEq.sub_right (by omega) (by omega) h₁))

theorem dichotomy (hv : 1 < v) (ht : v < 2) (ha : ¬site v G.rho)
    (hs : site v z) (hz : z < 2) :
    score (G.word v) z ≤ score (G.word v) v ∨
      1 + score (G.word v) v ≤ score (G.word v) z := by
  rcases lt_or_gt_of_ne (show z ≠ G.rho from fun h => ha (h ▸ hs)) with h|h
  · exact Or.inl ((G.at_start hv ht hs h).le.trans (Words.lower _ _))
  obtain ⟨k,hk⟩ := G.congruent hv ht hs hz h
  rcases le_or_gt k 0 with hl|hl
  · left; linarith [show (k:ℝ) ≤ 0 by exact_mod_cast hl]
  · right; linarith [show (1:ℝ) ≤ k by exact_mod_cast (show (1:ℤ) ≤ k by omega)]

theorem impossible (hir : Irrational (∑' a, weight ordinary a)) (G : Family (q:ℝ)) : False := by
  obtain ⟨v,hv,ht,ha⟩ := avoid G.rho
  obtain ⟨h₁,h₂⟩ := G.apex hv ht hir
  rcases le_or_gt (score (G.word v) v) (beta/2) with hl|hl
  · exact compare (G.word v) hv ht h₁ hl (G.above_one v) rfl
      (fun _ hs hz => G.dichotomy hv ht ha hs hz)
  have he := flip_high (G.word v) v hv.le ht (G.above_one v v hv.le)
  apply compare (invert (G.word v)) (b:=beta-score (G.word v) v) hv ht (by linarith)
    (by linarith) (fun _ hw _ hh => hw.not_gt hh.1) (by linarith)
  intro w hs hw
  rcases G.dichotomy hv ht ha hs hw with hc|hc
  · rcases lt_or_ge w 1 with h|h
    · exact Or.inr (by linarith [flip_same (G.word v) w h])
    have hr : G.rho < w := lt_of_le_of_ne (G.range.2.trans h) (fun e => ha (e.symm ▸ hs))
    obtain ⟨k,hk⟩ := G.congruent hv ht hs hw hr
    have hn : 0 ≤ k := by
      by_contra! h'
      have : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [Words.lower (G.word v) w,beta_lt]
    exact Or.inl (by linarith [flip_high (G.word v) w h hw (G.above_one v w h),
      show (0:ℝ) ≤ k by exact_mod_cast hn])
  · exact Or.inl (by linarith [flip_same (G.word v) w (lt_of_not_ge fun h =>
      by linarith [high_cap (G.word v) w (G.above_one v w h),beta_lt])])

end FixedShifts.Screen.Family
