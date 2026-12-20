module
public import FixedShifts.ScaleLimit

@[expose] public section
noncomputable section
namespace FixedShifts.Screen.Family
open Filter Finset Topology Words
open scoped Classical
variable {x : ℝ} (G : Family x) {v z : ℝ}

def word (v : ℝ) : Word := fun z j => z < 1 ∧ ∀ᶠ R in G.f, R.point v z + j ∈ R.A

theorem above_one (v z : ℝ) (hz : 1 ≤ z) (j : ℕ) : ¬ G.word v z j := fun h => hz.not_gt h.1

theorem bit (hv : 1 < v) (ht : v < 2) (hs : site v z) (j : ℕ) (hj : 0 < j) :
    ∀ᶠ R in G.f, R.point v z + j ∈ R.A ↔ G.word v z j := by
  have he : G.word v z j ↔ ∀ᶠ R in G.f, R.point v z + j ∈ R.A := by
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    have h' := le_of_tendsto_of_tendsto (G.points hv ht hs) (G.relative 1) (by
      filter_upwards [h] with R hr
      have := (R.app.limits _ hr).2
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (by omega : R.point v z ≤ 1*R.n))
    have hz : z ≤ 1 := by simpa using h'
    apply lt_of_le_of_ne hz
    intro eq
    obtain ⟨R,hR,ha⟩ := (h.and (G.positioned hv ht hs (p:=1) le_rfl)).exists
    have := (R.app.limits _ hR).2
    have h₁ := ha.1
    subst z
    have h₂ := R.npos
    have h₃ := R.pitch_pos hv ht
    have h₄ : (R.n:ℝ)*R.pitch v*v ≤ R.u := by
      have hh := Nat.floor_le (show 0 ≤ R.Q/v from div_nonneg R.Q_pos.le (by linarith))
      change ↑(R.step v) ≤ R.Q/v at hh
      rw [le_div_iff₀ (by linarith : 0 < v),Trial.Q,le_div_iff₀ (by positivity)] at hh
      unfold Trial.pitch
      push_cast
      linarith only [hh]
    rw [Trial.origin] at h₁
    have hpos : 0 < v := by linarith
    have hle : (R.n:ℝ) ≤ R.point v 1 := by
      rw [h₁]
      field_simp
      linarith only [h₄]
    have : R.n ≤ R.point v 1 := by exact_mod_cast hle
    omega
  simp_rw [he]
  by_cases hc : ∀ᶠ R in G.f, R.point v z + j ∈ R.A
  · exact hc.mono fun R h => iff_of_true h hc
  · have hh : ∀ᶠ R in G.f, R.point v z + j ∉ R.A :=
      Ultrafilter.frequently_iff_eventually.mp (fun e => hc (e.mono fun _ hh => by simpa using hh))
    exact hh.mono fun R h => iff_of_false h hc

theorem at_start (hv : 1 < v) (ht : v < 2) (hs : site v z) (hz : z < G.rho) :
    score (G.word v) z = 0 := by
  have pos : 0 < z := by
    obtain ⟨a,l,rfl⟩ := hs
    have : 0 < v := by linarith
    positivity
  unfold score
  refine Eq.trans (b := ∑' _p : ℕ × ℕ, (0:ℝ)) ?_ (by simp)
  apply tsum_congr
  intro p
  apply ite_eq_right
  intro h
  have hs' := site_div hs (Nat.succ_pos p.1)
  have he : z/↑(p.1+1:ℕ) < G.rho := lt_of_le_of_lt
    (div_le_self pos.le (by exact_mod_cast Nat.succ_pos _)) hz
  have hh := G.margin (G.points hv ht hs') G.proportion he (p.2+1)
  push_cast at hh
  obtain ⟨R,ha,hb⟩ := (hh.and h.2).exists
  exact ha.not_ge (R.app.limits _ hb).1.le

theorem stable (hv : 1 < v) (ht : v < 2) (hs : site v z) (hz : z < 2) (j : ℕ) :
    ∀ᶠ R in G.f, R.term (R.point v z) j = place (G.word v) z j := by
  have he : ∀ᶠ R in G.f, ∀ a ∈ (j+1).divisors,
      R.point v z / a + (j+1)/a ∈ R.A ↔ G.word v (z/↑a) ((j+1)/a) := by
    rw [eventually_all_finset]
    intro a ha
    have hd := Nat.dvd_of_mem_divisors ha
    have hp := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
    have hq := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd) hp
    filter_upwards [G.index_div hv ht hs hp,G.bit hv ht (site_div hs hp) _ hq] with R hr hb
    rwa [hr]
  filter_upwards [he,G.sampled hv ht hs hz 0,G.grow.eventually (eventually_ge_atTop (j+1)),
    G.late.eventually (eventually_ge_atTop (j+1))] with R h ht' hk hm
  have hd : j+1 ∈ Icc 1 (depth R.k) := mem_Icc.mpr ⟨Nat.succ_pos _,hk.trans
    (by rw [depth,sq]; exact Nat.le_mul_of_pos_right _ (by have := R.kl; omega))⟩
  rw [Trial.term,R.exact_count ht'.1 hd hm,place,filter_congr h]

theorem values (hv : 1 < v) (ht : v < 2) (hs : site v z) (hz : z < 2) :
    Tendsto (fun R => R.value (R.point v z)) G.f (𝓝 (score (G.word v) z)) := by
  rw [← placed]
  unfold Trial.value
  refine tendsto_tsum_of_dominated_convergence (f:=fun (R : Trial x) j => R.term (R.point v z) j)
    ((summable_nat_add_iff 1).mpr envelope_sum) (fun j => ?_) ?_
  · exact tendsto_const_nhds.congr' ((G.stable hv ht hs hz j).mono fun _ h => h.symm)
  filter_upwards [G.sampled hv ht hs hz 0] with R h
  exact R.enveloped h.1

theorem nets (hv : 1 < v) (ht : v < 2) (hs : site v z) (hz : z < 2) :
    Tendsto (fun R => R.net (R.point v z)) G.f (𝓝 (score (G.word v) z)) := by
  have hd : Tendsto (fun R => 2*R.n-2-R.point v z) G.f atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [G.sampled hv ht hs hz (a+2)] with R hr
    omega
  have he : Tendsto (fun R => R.discrepancy (R.point v z)) G.f (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (unit_zero.comp hd)
    · filter_upwards [G.sampled hv ht hs hz 2] with R hr
      exact (R.error_le hr.2.le).1
    · filter_upwards [G.sampled hv ht hs hz 2] with R hr
      exact (R.error_le hr.2.le).2
  simpa only [Trial.net,sub_zero] using (G.values hv ht hs hz).sub he

end FixedShifts.Screen.Family
