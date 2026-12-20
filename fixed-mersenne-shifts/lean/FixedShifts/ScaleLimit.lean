module
public import FixedShifts.Sampling

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Filter Finset Topology Words
variable {x : ℝ}

structure Family (x : ℝ) where
  V : Ultrafilter (Trial x)
  grow : Tendsto Trial.k (V : Filter (Trial x)) atTop
  late : Tendsto Trial.m (V : Filter (Trial x)) atTop
  rho : ℝ
  range : rho ∈ Set.Icc (0:ℝ) 1
  proportion : Tendsto (fun R => (R.m:ℝ)/R.n) (V : Filter (Trial x)) (𝓝 rho)

namespace Family
variable (G : Family x) {v z : ℝ}

abbrev f := (G.V : Filter (Trial x))
instance : G.f.NeBot := by unfold f; infer_instance

theorem scales : Tendsto Trial.n G.f atTop :=
  tendsto_atTop_mono (fun R => (R.app.limits _ R.app.last).1.le) G.late

theorem Q_top : Tendsto Trial.Q G.f atTop :=
  tendsto_atTop_mono Trial.Q_large ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp G.grow)

theorem origins (hv : 1 < v) :
    Tendsto (fun R => R.origin v / (R.n:ℝ)) G.f (𝓝 v) := by
  have hp : 0 < v := by linarith
  have h := tendsto_nat_floor_div_atTop.comp (G.Q_top.atTop_div_const hp)
  have h' := (tendsto_const_nhds (x:=v)).div h one_ne_zero
  rw [div_one] at h'
  refine h'.congr fun R => ?_
  change v / ((R.step v:ℝ) / (R.Q/v)) = _
  have hq := R.Q_pos
  rw [div_div_eq_mul_div,mul_div_cancel₀ _ hp.ne']
  unfold Trial.origin Trial.Q Trial.pitch
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem positioned (hv : 1 < v) (ht : v < 2) (hs : site v z) {p : ℕ} (hp : 1 ≤ p) :
    ∀ᶠ R in G.f, (↑(R.point v z):ℝ) = z/v * R.origin v ∧ p ∣ R.point v z ∧
      ∃ t ∈ Icc 1 (width R.k), R.u = t * R.point v z := by
  obtain ⟨a,l,hz⟩ := hs
  filter_upwards [G.grow.eventually (eventually_ge_atTop (a+l+p+6))] with R h
  have h₁ : a+1 ≤ 2^(R.k-4) := le_trans (by omega : a+1 ≤ R.k-4) Nat.lt_two_pow_self.le
  have h₂ : p ≤ size R.k := le_trans (by omega : p ≤ 8*R.k) Nat.lt_two_pow_self.le
  exact R.align hv ht a l hz (by omega) h₁ (mem_Icc.mpr ⟨hp,by omega⟩)

theorem points (hv : 1 < v) (ht : v < 2) (hs : site v z) :
    Tendsto (fun R => (R.point v z:ℝ)/R.n) G.f (𝓝 z) := by
  have he := (G.origins hv).const_mul (z/v)
  rw [div_mul_cancel₀ _ (by linarith : v ≠ 0)] at he
  apply he.congr'
  filter_upwards [G.positioned hv ht hs (p:=1) le_rfl] with R h
  rw [h.1,mul_div_assoc]

theorem margin {a b : Trial x → ℕ} {s t : ℝ}
    (ha : Tendsto (fun R => (a R:ℝ)/R.n) G.f (𝓝 s))
    (hb : Tendsto (fun R => (b R:ℝ)/R.n) G.f (𝓝 t)) (h : s < t) (j : ℕ) :
    ∀ᶠ R in G.f, a R + j < b R := by
  have hj := ha.add ((tendsto_natCast_atTop_iff.mpr G.scales).const_div_atTop (j:ℝ))
  rw [add_zero] at hj
  filter_upwards [hj.eventually_lt hb h] with R hr
  have hp := R.npos
  rw [← add_div,div_lt_div_iff_of_pos_right (by positivity)] at hr
  exact_mod_cast hr

theorem relative (a : ℕ) :
    Tendsto (fun R => (↑(a*R.n):ℝ)/R.n) G.f (𝓝 (a:ℝ)) := by
  refine tendsto_const_nhds.congr fun R => ?_
  have := R.npos
  push_cast
  field_simp

theorem sampled (hv : 1 < v) (ht : v < 2) (hs : site v z) (hz : z < 2) (j : ℕ) :
    ∀ᶠ R in G.f, R.Test (R.point v z) ∧ R.point v z + j < 2*R.n := by
  have h := G.margin (G.points hv ht hs) (G.relative 2) (by norm_num; exact hz) j
  filter_upwards [G.positioned hv ht hs (p:=1) le_rfl,h] with R hr hj
  exact ⟨⟨by omega,hr.2.2⟩,hj⟩

theorem site_div (hs : site v z) {a : ℕ} (ha : 0 < a) : site v (z/a) := by
  obtain ⟨b,l,rfl⟩ := hs
  refine ⟨(b+1)*a-1,l,?_⟩
  rw [Nat.cast_sub (Nat.mul_pos (Nat.succ_pos b) ha),Nat.cast_one,sub_add_cancel]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem index_div (hv : 1 < v) (ht : v < 2) (hs : site v z) {a : ℕ} (ha : 0 < a) :
    ∀ᶠ R in G.f, R.point v z / a = R.point v (z/a) := by
  filter_upwards [G.positioned hv ht hs ha,G.positioned hv ht (site_div hs ha) (p:=1) le_rfl]
    with R h h'
  have he : (↑(R.point v z / a):ℝ) = R.point v (z/a) := by
    rw [Nat.cast_div h.2.1 (by positivity),h.1,h'.1]
    ring
  exact_mod_cast he

end Family
end FixedShifts.Screen
