module
public import FixedShifts.Coincide

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Filter Topology
variable {q : ℚ}

theorem threshold (hir : Irrational (∑' a, weight ordinary a)) (q : ℚ) :
    ∃ b : ℕ, ∀ R : Trial (q:ℝ), b ≤ R.k → b ≤ R.m → False := by
  by_contra! h
  choose r hr using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let V := U.map r
  have grow : Tendsto Trial.k (V : Filter (Trial (q:ℝ))) atTop := by
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    exact (tendsto_atTop_mono (fun a => (hr a).1) tendsto_id).mono_left (Ultrafilter.of_le _)
  have late : Tendsto Trial.m (V : Filter (Trial (q:ℝ))) atTop := by
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    exact (tendsto_atTop_mono (fun a => (hr a).2.1) tendsto_id).mono_left (Ultrafilter.of_le _)
  let f := fun R : Trial (q:ℝ) => (R.m:ℝ)/R.n
  have hp : (V.map f : Filter ℝ) ≤ 𝓟 (Set.Icc 0 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    apply Filter.mem_of_superset Filter.univ_mem
    intro R _
    change (R.m:ℝ)/R.n ∈ Set.Icc (0:ℝ) 1
    exact ⟨by positivity,div_le_one_of_le₀
      (by exact_mod_cast (R.app.limits _ R.app.last).1.le) (by positivity)⟩
  obtain ⟨s,hs,ht⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (V.map f) hp
  rw [Ultrafilter.coe_map] at ht
  exact Family.impossible (q:=q) hir ⟨V,grow,late,s,hs,ht⟩

def band (n : ℕ) := Nat.log 2 n / 4

theorem band_ge {n b : ℕ} (h : 2^(4*b) ≤ n) : b ≤ band n := by
  rw [band,Nat.le_div_iff_mul_le (by decide),mul_comm]
  exact Nat.le_log_of_pow_le (by decide) h

theorem band_lo {n : ℕ} (hn : 0 < n) : 2^(4*band n) ≤ n :=
  Nat.pow_le_of_le_log hn.ne' (by unfold band; rw [mul_comm]; exact Nat.div_mul_le_self _ _)
theorem band_hi (n : ℕ) : n < 2^(4*(band n+1)) :=
  Nat.lt_pow_of_log_lt (by decide) (by unfold band; omega)

theorem max_bands {n k : ℕ} : n < limit k (band n) := by
  rw [limit_eq]
  exact (band_hi n).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem normalize (x : ℚ) (hx : 0 < x) :
    ∃ (a : ℕ) (q : ℚ), 0 < (q:ℝ) ∧ (q:ℝ) ≤ 1 ∧
      ∀ m ≥ a, (x:ℝ)/2^m = (q:ℝ)/2^(m-a) := by
  obtain ⟨a,ha⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℚ) < 2)).eventually (eventually_ge_atTop x) |>.exists
  refine ⟨a,x/2^a,by positivity,?_,?_⟩
  · exact_mod_cast div_le_one_of_le₀ ha (by positivity)
  intro m hm
  push_cast
  rw [div_div,← pow_add,Nat.add_sub_of_le hm]

theorem pattern_no (hir : Irrational (∑' a, weight ordinary a)) (q : ℚ) :
    ∃ b : ℕ, ∀ F : Schedule, (∀ᶠ i in atTop, b ≤ F.K i) →
      ∀ᶠ m : ℕ in atTop, ∀ n A, ¬Near F.pattern ((q:ℝ)/2^m) m n A := by
  obtain ⟨b,hb⟩ := threshold hir q
  refine ⟨b,fun F h => ?_⟩
  obtain ⟨i,hi⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (2^(4*(i+F.start))),eventually_ge_atTop b,
    eventually_ge_atTop 2] with m hm hn ht
  intro n A ha
  have hl := (ha.limits _ ha.last).1
  have hb' := band_ge (n:=n) (hm.trans hl.le)
  have he (d : ℕ) (hd : d ∈ A) : shift F.pattern d = 1 ↔ F.moved d := by
    have hs := (ha.limits d hd).1
    simp [shift,F.pattern_iff,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  let R : Trial (q:ℝ) := ⟨F,band n,m,n,F.pattern,A,by omega,band_lo (by omega),band_hi _,
    ht,ha,fun d hd => (he d hd).mp,fun d hd h => Or.inl fun hh =>
      (by have := (he d hd).mpr hh; omega)⟩
  exact hb R (hi _ (show i ≤ band n by omega)) hn

end FixedShifts.Screen
