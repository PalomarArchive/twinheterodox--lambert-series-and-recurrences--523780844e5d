module

public import ReciprocalMass.Layers
public import ReciprocalMass.Many

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve.Window
open Finset Real Scale
open scoped Classical

variable (A : Window) {S U : Finset ℕ} {a j : ℕ} {r B g P δ : ℝ}

theorem direct_sum (a : ℕ) (hj : 0 < j) (hj' : (j:ℝ) ≤ A.M/2) (hs : ∀ v ∈ S, 0 < v) :
    ∑ v ∈ S, A.hits a j v ≤ A.base*exp (A.t/20) * ∑ v ∈ S, unitMass v := by
  rw [mul_sum]
  exact sum_le_sum fun v h => A.direct a hj hj' (hs v h)

theorem aggregate (hj : 0 < j) (hj' : (j:ℝ) ≤ A.M/2)
    (hg : 0 ≤ g) (ha : ∀ n : ℕ, n ≡ a [MOD A.W] → (Nat.gcd (n+j) A.W:ℝ) ≤ g)
    (hz : Zone U unitMass r A.u) (hr : 0 ≤ r)
    (hs : S ⊆ U) (hu : ∀ v ∈ S, 0 < v ∧ (v:ℝ) < A.M)
    (hB : 1 ≤ B) (hb : ∀ v ∈ S, A.gain v B) :
    ∑ v ∈ S, A.hits a j v ≤
      A.base * (2*B*g*((∑ v ∈ S, unitMass v)+8*r)+r) := by
  let m := ⌊A.t/4⌋₊
  have hm : (m:ℝ) ≤ A.t/4 := Nat.floor_le (by linarith [A.large])
  have hx := A.base_pos
  have h₀ := zero_le_one.trans hB
  have hi := layers (S := S) (f := A.hits a j) m (C := A.base*(2*B*g))
    (by positivity) hr hz hs (fun v hv => (hu v hv).2) fun k hk v hv h =>
      A.one a j (by positivity) ((Nat.cast_le.mpr hk).trans hm) (hu v hv).1 h (hb _ hv) hg ha
  let F := S \ inner S A.u m
  have hm' : ∑ v ∈ F, unitMass v ≤ r * exp (-m) := by
    have h := zone_part (S := F) hz (sub_le_self _ (exp_pos (-m)).le)
      (fun _ hv => hs (mem_sdiff.mp hv).1) fun v hv =>
        ⟨le_of_not_gt fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩),
          (hu v (mem_sdiff.mp hv).1).2⟩
    simpa only [sub_sub_cancel] using h
  have hd : ∑ v ∈ F, A.hits a j v ≤ A.base * r := by
    refine (A.direct_sum a hj hj' fun v hv => (hu v (mem_sdiff.mp hv).1).1).trans
      ((mul_le_mul_of_nonneg_left hm' (by positivity)).trans ?_)
    rw [mul_mul_mul_comm,← exp_add]
    apply mul_le_of_le_one_right (by positivity)
    apply exp_le_one_iff.mpr
    have h : A.t/4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [A.large]
  have hi' := hi.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_of_le_one_right (by positivity)
      (sub_le_self 1 (exp_pos _).le)) _) (by positivity))
  rw [← sum_sdiff (show inner S A.u m ⊆ S from filter_subset ..)]
  exact (add_le_add hd hi').trans_eq (by ring)

theorem early (hj : 0 < j) (hj' : (j:ℝ) ≤ A.M/2)
    (hg : 1 ≤ g) (ha : ∀ n : ℕ, n ≡ a [MOD A.W] → (Nat.gcd (n+j) A.W:ℝ) ≤ g)
    (hz : Zone A.U unitMass r A.u) (hr : 0 ≤ r) (hr' : r ≤ δ)
    (hc : r*width A.t ≤ δ)
    (hs : S ⊆ A.U) (hu : ∀ v ∈ S, radius A.z ≤ v ∧ (v:ℝ) < A.M) :
    ∑ v ∈ S, A.hits a j v ≤ A.base * (40*g*δ) := by
  have hm : ∑ v ∈ S, unitMass v ≤ δ := by
    have he := zone_part hz (sub_le_self _ A.wpos) hs hu
    rw [sub_sub_cancel] at he; exact he.trans hc
  have h₀ := zero_le_one.trans hg
  refine (A.aggregate hj hj' h₀ ha hz hr hs (fun v hv =>
    ⟨by exact_mod_cast (zero_lt_one.trans (radius_gt _)).trans_le (hu v hv).1,(hu v hv).2⟩)
    (by norm_num) (fun v hv => A.gain_local (hs hv))).trans ?_
  apply mul_le_mul_of_nonneg_left _ A.base_pos.le
  nlinarith [mul_le_mul_of_nonneg_left hm h₀,mul_le_mul_of_nonneg_left hr' h₀]

theorem late (hj : 0 < j) (hj' : (j:ℝ) ≤ A.M/2)
    (hg : 1 ≤ g) (ha : ∀ n : ℕ, n ≡ a [MOD A.W] → (Nat.gcd (n+j) A.W:ℝ) ≤ g)
    (hz : Zone U unitMass r A.u) (hr : 0 ≤ r) (hr' : r ≤ P)
    (hP : 1 ≤ P) (hm : ∑ v ∈ U, unitMass v ≤ P)
    (hd : 1 < A.D) (hd' : 60000*A.t ≤ A.D * log A.D)
    (hs : S ⊆ U) (hu : ∀ v ∈ S, 0 < v ∧ (v:ℝ) < A.M) :
    ∑ v ∈ S, A.hits a j v ≤ A.base * (20*g*P*exp (A.J/5)) := by
  let Q (v : ℕ) := (#v.primeFactors:ℝ) ≤ 10*A.t
  let G := S.filter Q
  let F := S.filter fun v => ¬Q v
  have h₁ : G ⊆ S := filter_subset ..
  have h₂ : F ⊆ S := filter_subset ..
  have he : 1 ≤ exp (A.J/5) := one_le_exp (by positivity)
  have hg' := zero_le_one.trans hg
  have ht := A.base_pos
  have hgood := A.aggregate hj hj' hg' ha hz hr (h₁.trans hs) (fun v hv => hu v (h₁ hv)) he
    fun v hv => A.gain_few hd hd' (mem_filter.mp hv).2
  have hsmall : ∑ v ∈ F, A.hits a j v ≤ A.base := by
    have hx := many A.large (S := F) fun v hv =>
      ⟨(hu _ (h₂ hv)).1,(hu _ (h₂ hv)).2.le.trans (radius_mono A.upper),
        lt_of_not_ge (mem_filter.mp hv).2⟩
    refine (A.direct_sum a hj hj' fun v hv => (hu _ (h₂ hv)).1).trans
      ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
    rw [mul_assoc,← exp_add]
    exact mul_le_of_le_one_right ht.le (exp_le_one_iff.mpr (by linarith [A.large]))
  have hb := (sum_le_sum_of_subset_of_nonneg (h₁.trans hs) fun v _ _ => unit_nn v).trans hm
  rw [← sum_filter_add_sum_filter_not S Q]
  refine (add_le_add hgood hsmall).trans ?_
  conv => lhs; rhs; rw [← mul_one A.base]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ht.le
  have h₃ : (∑ v ∈ G, unitMass v)+8*r ≤ 9*P := by linarith
  have h₄ := one_le_mul_of_one_le_of_one_le he hg
  nlinarith only [hr',hP,mul_le_mul_of_nonneg_right h₄ (zero_le_one.trans hP),
    mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans h₄)]

end ReciprocalMass.Sieve.Window
