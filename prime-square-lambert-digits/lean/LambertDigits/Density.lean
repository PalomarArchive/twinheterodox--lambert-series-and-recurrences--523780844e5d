module

public import LambertDigits.Coprime

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem jump (b j d : ℕ) (hb : 2 ≤ b) (hj : 0 < j) (hd : j < d) :
    phase b d (d-j) - phase b d 0 =
      (1 + 1/((b:ℝ)^d-1)) / (b:ℝ)^j - 1/((b:ℝ)^d-1) := by
  simp only [phase,Nat.mod_eq_of_lt (show d-j<d by omega),Nat.zero_mod,pow_zero]
  congr 1
  have h : (b:ℝ)^d-1 ≠ 0 := by linarith [SparseLambert.power b d hb (by omega)]
  field_simp
  rw [← pow_add,Nat.sub_add_cancel hd.le,sub_add_cancel]

theorem shift_fresh (b j : ℕ) (D : Set ℕ) (hb : 2 ≤ b) (hd : Sparse D)
    (hj : 0 < j) (x : UnitAddCircle) (hx : x ∈ modified b D) :
    x + ((1/(b:ℝ)^j:ℝ):UnitAddCircle) ∈ closure (modified b D) := by
  obtain ⟨r,v,hr,hv,rfl⟩ := hx
  have hb' : (1:ℝ)<b := by exact_mod_cast hb
  have ht : Tendsto (fun d : ℕ => (b:ℝ)^d-1) atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb').eventually (eventually_ge_atTop (c+1))]
      with d hh
    change c+1 ≤ (b:ℝ)^d at hh;linarith
  have hzero : Tendsto (fun d : ℕ => 1/((b:ℝ)^d-1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht
  have hs := ((hzero.const_add 1).div_const ((b:ℝ)^j)).sub hzero
  rw [add_zero,sub_zero] at hs
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop j).and
    (hr.and (Metric.tendsto_nhds.mp hs ε hε)))
  obtain ⟨d,hmem,hlt⟩ := hd.1.exists_gt N
  obtain ⟨hjd,hrd,he⟩ := hN d hlt.le
  let δ := phase b d (d-j) - phase b d 0
  refine ⟨((v+δ:ℝ):UnitAddCircle),⟨Function.update r d (d-j),v+δ,?_,?_,rfl⟩,?_⟩
  · filter_upwards [hr,eventually_gt_atTop d] with i hi h
    rw [Function.update_of_ne h.ne',hi]
  · have hh := hv.add (hasSum_ite_eq d δ)
    convert hh using 1
    funext i
    by_cases h : i=d
    · subst i;simp [hrd,selection,hmem,δ]
    simp [h]
  rw [AddCircle.coe_add,dist_add_left]
  apply (distance ..).trans_lt
  rw [abs_sub_comm,← Real.dist_eq,show δ = _ from jump _ _ _ hb hj hjd]
  exact he

theorem dense_fractions (b : ℕ) (S : Set UnitAddCircle) (hb : 2 ≤ b) (hne : S.Nonempty)
    (hc : IsClosed S) (h : ∀ j : ℕ, 0 < j → ∀ x ∈ S, x + ((1/(b:ℝ)^j:ℝ):UnitAddCircle) ∈ S) :
    S = Set.univ := by
  obtain ⟨x,hx⟩ := hne
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨r,hr,he⟩ : y-x ∈ ((↑):ℝ → UnitAddCircle) '' Set.Ico 0 (0+1:ℝ) :=
    by rw [AddCircle.coe_image_Ico_eq];exact Set.mem_univ _
  have hb' : (1:ℝ)<b := by exact_mod_cast hb
  rw [← hc.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  have ht : Tendsto (fun j : ℕ => 1/(b:ℝ)^j) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb')
  obtain ⟨j,hj,hj'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const hε)).exists
  let δ : ℝ := 1/(b:ℝ)^j
  have hδ : 0 < δ := by unfold δ;positivity
  have hv : ∀ n : ℕ, x + n • (δ:UnitAddCircle) ∈ S := by
    intro n;induction n with
    | zero => simpa using hx
    | succ n ih => rw [succ_nsmul,← add_assoc];exact h j hj _ ih
  let m := ⌊r/δ⌋₊
  refine ⟨_,hv m,?_⟩
  have hy : y = x + (r:UnitAddCircle) := by rw [he,add_sub_cancel]
  rw [hy,dist_add_left,← AddCircle.coe_nsmul,nsmul_eq_mul]
  apply (distance ..).trans_lt
  have hm : (m:ℝ)*δ ≤ r := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hr.1 hδ.le))
  have hg : r < ((m:ℝ)+1)*δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  change δ < ε at hj'
  linarith

theorem full_support (b : ℕ) (D : Set ℕ) (hb : 2 ≤ b) (hd : Sparse D) :
    (law b (selection D)).support = Set.univ := by
  have h : closure (modified b D) = Set.univ := by
    apply dense_fractions b _ hb ⟨_,subset_closure (original_modified b D hb hd)⟩ isClosed_closure
    intro j hj
    exact closure_minimal (fun x hx => shift_fresh b j D hb hd hj x hx)
      (isClosed_closure.preimage (continuous_id.add continuous_const))
  exact Set.eq_univ_of_univ_subset (h ▸
    closure_minimal (realizable b D hb hd) Measure.isClosed_support)

end LambertDigits
