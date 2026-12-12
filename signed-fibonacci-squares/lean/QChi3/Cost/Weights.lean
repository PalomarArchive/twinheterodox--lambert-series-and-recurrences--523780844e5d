module

public import QChi3.Statements

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

-- Cluster bookkeeping adapted from telaviv/lucas-b-irrationality, LucasB/Cost/Cluster.lean (`clusterSize_eq`, `sum_cluster`,
-- `Bsum_real`; same authors, same Mathlib v4.35.0). Changes: our `clusterSize M e l = (M − l)/e + 1` is the frozen
-- closed form (no filter), the clusters run over `1 ≤ l ≤ e`, and the costs are `c_A`, `c_B` of [P] §6.1.

/-!
# Pointwise bounds for `Ē(d)` ([P] §5, §6.1 "The weights are exact piecewise-affine functions")

`c_A(m) = ⌊(m+2)²/4⌋` (the A2 cluster cost without exception rows) and `c_B(m) = ⌊(m−1)²/4⌋` (case B).

Case A (`3 ∤ d`), `q = ⌊M/d⌋`:
* `EbarA_seg`: for `d < M`, `Ē(d) ≤ M(c_A(q+1) − c_A(q)) + d((q+1)c_A(q) − q c_A(q+1))` (chord; exception rows dropped);
* `EbarA_q1`: for `M/2 < d < M`, `Ē(d) ≤ 2M − d/3 + 1` and `Ē(d) ≤ 3M − 5d/3 + 2` (exception rows used);
* `EbarA_big`: for `M ≤ d`, `3Ē(d) + 2d ≤ 6M + 6` (case A1);
* `EbarA_tail`: for `d < M`, `4 d Ē(d) ≤ (M + 3d)²`.

Case B (`d = 3e`): `Ē(3e) = W_B(e) + ρ(e)` (`Ebar_three`), with the chord bound `WB_seg`, `4 e W_B(e) ≤ M²`
(`WB_tail`), `W_B(e) = 0` for `e > M/2` (`WB_zero`), and `ρ(e) ≤ 9K/8 − e` for `M = ⌊7K/8⌋` (`rho_le`).
-/

open Finset

namespace QChi3.Cost

/-- The A2 cluster cost `c_A(m) = ⌊(m+2)²/4⌋`. -/
def cA (m : ℕ) : ℕ := (m + 2) ^ 2 / 4

/-- The case-B cluster cost `c_B(m) = ⌊(m−1)²/4⌋`. -/
def cB (m : ℕ) : ℕ := (m - 1) ^ 2 / 4

/-- `∑_{j<m} (m + 1 − 2j)`. -/
def SA (m : ℕ) : ℕ := ∑ j ∈ range m, (m + 1 - 2 * j)

theorem SA_succ_succ (m : ℕ) : SA (m + 2) = SA m + (m + 3) + (if m = 0 then 1 else 0) := by
  unfold SA
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have h : ∀ j ∈ range m, m + 2 + 1 - 2 * (j + 1) = m + 1 - 2 * j := fun j _ => by omega
  rw [Finset.sum_congr rfl h]
  split_ifs with h0
  · subst h0; simp
  · omega

theorem SA_le_cA (m : ℕ) : SA m ≤ cA m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h3 : m ≤ 2
    · interval_cases m <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [SA_succ_succ, if_neg (by omega)]
      have hk := ih k (by omega)
      unfold cA at hk ⊢
      have e : (k + 2 + 2) ^ 2 = (k + 2) ^ 2 + 4 * (k + 3) := by ring
      rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 4)]
      omega

theorem four_cA_le (m : ℕ) : 4 * cA m ≤ (m + 2) ^ 2 := by
  unfold cA; have := Nat.div_mul_le_self ((m + 2) ^ 2) 4; omega

theorem four_cB_le (m : ℕ) : 4 * cB m ≤ (m - 1) ^ 2 := by
  unfold cB; have := Nat.div_mul_le_self ((m - 1) ^ 2) 4; omega

theorem gammaA_le (d M l j : ℕ) : gammaA d M l j ≤ clusterSize M d l + 1 - 2 * j := by
  unfold gammaA; split_ifs <;> omega

theorem inner_le_SA (d M l : ℕ) :
    ∑ j ∈ range (clusterSize M d l), gammaA d M l j ≤ SA (clusterSize M d l) :=
  Finset.sum_le_sum fun j _ => gammaA_le d M l j

/-! ### Cluster sizes -/

theorem clusterSize_eq {M e l : ℕ} (hl : 1 ≤ l) (hle : l ≤ e) (_heM : e ≤ M) :
    clusterSize M e l = if l ≤ M % e then M / e + 1 else M / e := by
  have he : 0 < e := by omega
  unfold clusterSize
  have hK := Nat.div_add_mod M e
  have hs := Nat.mod_lt M he
  set q := M / e
  set s := M % e
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hK; omega
    · exact h
  split_ifs with h
  · congr 1
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; omega
    · rw [add_mul, one_mul, mul_comm]; omega
  · obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [hq'] at hK ⊢
    congr 1
    apply Nat.div_eq_of_lt_le
    · rw [mul_add, mul_one] at hK; rw [mul_comm]; omega
    · rw [mul_add, mul_one] at hK; rw [add_mul, one_mul, mul_comm]; omega

theorem sum_cluster (f : ℕ → ℕ) {M e : ℕ} (he : 1 ≤ e) (heM : e ≤ M) :
    ∑ l ∈ Icc 1 e, f (clusterSize M e l) = M % e * f (M / e + 1) + (e - M % e) * f (M / e) := by
  have hs := Nat.mod_lt M (by omega : 0 < e)
  have h1 : ∀ l ∈ Icc 1 e, f (clusterSize M e l) = if l ≤ M % e then f (M / e + 1) else f (M / e) := by
    intro l hl
    have hl' := mem_Icc.mp hl
    rw [clusterSize_eq hl'.1 hl'.2 heM]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul]
  have c1 : (Icc 1 e).filter (fun l => l ≤ M % e) = Icc 1 (M % e) := by
    ext l; simp only [mem_filter, mem_Icc]; omega
  have c2 : (Icc 1 e).filter (fun l => ¬ l ≤ M % e) = Ioc (M % e) e := by
    ext l; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
  rw [c1, c2, Nat.card_Icc, Nat.card_Ioc, Nat.add_sub_cancel]

/-- The chord form of the cluster sum (exact). -/
theorem chord_real (c : ℕ → ℕ) {M e : ℕ} (he : 1 ≤ e) (heM : e ≤ M) :
    ((M % e * c (M / e + 1) + (e - M % e) * c (M / e) : ℕ) : ℝ) =
      M * ((c (M / e + 1) : ℝ) - c (M / e)) + e * (((M / e : ℕ) + 1) * (c (M / e) : ℝ) - (M / e : ℕ) * c (M / e + 1)) := by
  have hK := Nat.div_add_mod M e
  have hs := Nat.mod_lt M (by omega : 0 < e)
  have hKr : (M : ℝ) = e * (M / e : ℕ) + (M % e : ℕ) := by exact_mod_cast hK.symm
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), hKr]
  ring

theorem div_eq_of_seg {M q d : ℕ} (hq : 1 ≤ q) (h1 : M / (q + 1) < d) (h2 : d ≤ M / q) :
    M / d = q ∧ 1 ≤ d ∧ d ≤ M ∧ d * q ≤ M := by
  have hd : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) h1
  have hdK : d ≤ M := h2.trans (Nat.div_le_self M q)
  have a1 : d * q ≤ M := (Nat.le_div_iff_mul_le (by omega)).mp h2
  have a2 : M < d * (q + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h1
  refine ⟨?_, hd, hdK, a1⟩
  apply le_antisymm
  · have : M / d < q + 1 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact a2)
    omega
  · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact a1)

/-! ### Case A -/

theorem Ebar_A_small {K M d : ℕ} (hd : 1 ≤ d) (h3 : d % 3 ≠ 0) (hdM : d < M) :
    Ebar K M d = ∑ l ∈ Icc 1 d, ∑ j ∈ range (clusterSize M d l), gammaA d M l j := by
  unfold Ebar; rw [if_neg (by omega), if_pos h3, if_neg (by omega)]

theorem Ebar_A_big {K M d : ℕ} (hd : 1 ≤ d) (h3 : d % 3 ≠ 0) (hdM : M ≤ d) :
    Ebar K M d = 2 * ((M + 1) - (d + 2) / 3) := by
  unfold Ebar; rw [if_neg (by omega), if_pos h3, if_pos hdM]

theorem EbarA_le_clusters {K M d : ℕ} (hd : 1 ≤ d) (h3 : d % 3 ≠ 0) (hdM : d < M) :
    Ebar K M d ≤ ∑ l ∈ Icc 1 d, cA (clusterSize M d l) := by
  rw [Ebar_A_small hd h3 hdM]
  exact Finset.sum_le_sum fun l _ => (inner_le_SA d M l).trans (SA_le_cA _)

/-- On the segment `⌊M/d⌋ = q`, `Ē(d) ≤ M α_q + d β_q` with the chord coefficients of `c_A`. -/
theorem EbarA_seg {K M q d : ℕ} (hq : 1 ≤ q) (h1 : M / (q + 1) < d) (h2 : d ≤ M / q) (h3 : d % 3 ≠ 0)
    (hdM : d < M) :
    (Ebar K M d : ℝ) ≤ M * ((cA (q + 1) : ℝ) - cA q) + d * (((q : ℝ) + 1) * cA q - q * cA (q + 1)) := by
  obtain ⟨hdq, hd, hdK, -⟩ := div_eq_of_seg hq h1 h2
  have h := EbarA_le_clusters (K := K) hd h3 hdM
  rw [sum_cluster cA hd hdK] at h
  have hc := chord_real cA hd hdK
  rw [hdq] at hc h
  have : (Ebar K M d : ℝ) ≤ ((M % d * cA (q + 1) + (d - M % d) * cA q : ℕ) : ℝ) := by exact_mod_cast h
  rw [hc] at this
  exact this

/-- The tail bound `4 d Ē(d) ≤ (M + 3d)²` (the paper's `Ē(d) ≤ M²/(4d) + O(M)`). -/
theorem EbarA_tail {K M d : ℕ} (hd : 1 ≤ d) (h3 : d % 3 ≠ 0) (hdM : d < M) :
    4 * d * Ebar K M d ≤ (M + 3 * d) ^ 2 := by
  have h := EbarA_le_clusters (K := K) hd h3 hdM
  have hpt : ∀ l ∈ Icc 1 d, 4 * cA (clusterSize M d l) * d ^ 2 ≤ (M + 3 * d) ^ 2 := by
    intro l _
    have hc := four_cA_le (clusterSize M d l)
    have hm : clusterSize M d l * d ≤ M + d := by
      unfold clusterSize
      have := Nat.div_mul_le_self (M - l) d
      rw [add_mul, one_mul]; omega
    have hm2 : (clusterSize M d l + 2) * d ≤ M + 3 * d := by rw [add_mul]; omega
    have hsq : ((clusterSize M d l + 2) * d) ^ 2 ≤ (M + 3 * d) ^ 2 := Nat.pow_le_pow_left hm2 2
    calc 4 * cA (clusterSize M d l) * d ^ 2 ≤ (clusterSize M d l + 2) ^ 2 * d ^ 2 :=
          Nat.mul_le_mul_right _ hc
      _ = ((clusterSize M d l + 2) * d) ^ 2 := by ring
      _ ≤ _ := hsq
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, ← Finset.sum_mul,
    ← Finset.mul_sum] at hs
  have h4 : 4 * Ebar K M d * d ^ 2 ≤ 4 * (∑ l ∈ Icc 1 d, cA (clusterSize M d l)) * d ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  have h5 : d * (4 * d * Ebar K M d) ≤ d * (M + 3 * d) ^ 2 := by
    calc d * (4 * d * Ebar K M d) = 4 * Ebar K M d * d ^ 2 := by ring
      _ ≤ _ := h4.trans hs
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

theorem sum_indicator (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (c : ℕ) :
    ∑ l ∈ s, (if p l then c else 0) = c * (s.filter p).card := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero, mul_comm]

theorem inner_q1 {M d l : ℕ} (h2d : M < 2 * d) (hl : 1 ≤ l) (hld : l ≤ d) :
    ∑ j ∈ range (clusterSize M d l), gammaA d M l j =
      if l ≤ M - d then (if 3 * l < d then 3 else 4) else (if 3 * l < d then 0 else 2) := by
  by_cases h : l ≤ M - d
  · have hc : clusterSize M d l = 2 := by
      unfold clusterSize
      have : (M - l) / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      omega
    rw [hc, if_pos h]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, gammaA, hc]
    by_cases h3 : 3 * l < d <;> simp [h3]
  · have hc : clusterSize M d l = 1 := by
      unfold clusterSize
      have : (M - l) / d = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [hc, if_neg h]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, gammaA, hc]
    by_cases h3 : 3 * l < d <;> simp [h3]

theorem filter_third (d : ℕ) : ((Icc 1 d).filter (fun l => 3 * l < d)).card = (d - 1) / 3 := by
  have : (Icc 1 d).filter (fun l => 3 * l < d) = Icc 1 ((d - 1) / 3) := by
    ext l; simp only [mem_filter, mem_Icc]; omega
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

theorem filter_le (d r : ℕ) (hr : r ≤ d) : ((Icc 1 d).filter (fun l => l ≤ r)).card = r := by
  have : (Icc 1 d).filter (fun l => l ≤ r) = Icc 1 r := by
    ext l; simp only [mem_filter, mem_Icc]; omega
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

/-- The two bounds on `M/2 < d < M` (exception rows): `Ē + B⌊(d−1)/3⌋ ≤ A(M − d) + 2d`, `(A,B) = (2,1), (3,2)`. -/
theorem EbarA_q1_nat {K M d : ℕ} (h3 : d % 3 ≠ 0) (h2d : M < 2 * d) (hdM : d < M) (A B : ℕ)
    (hAB : (A = 2 ∧ B = 1) ∨ (A = 3 ∧ B = 2)) :
    Ebar K M d + B * ((d - 1) / 3) ≤ A * (M - d) + 2 * d := by
  have hd : 1 ≤ d := by omega
  rw [Ebar_A_small hd h3 hdM]
  have hpt : ∀ l ∈ Icc 1 d, ∑ j ∈ range (clusterSize M d l), gammaA d M l j +
      (if 3 * l < d then B else 0) ≤ (if l ≤ M - d then A else 0) + 2 := by
    intro l hl
    have hl' := mem_Icc.mp hl
    rw [inner_q1 h2d hl'.1 hl'.2]
    split_ifs <;> omega
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_indicator, sum_indicator, filter_third,
    filter_le d (M - d) (by omega), Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hs
  linarith

theorem EbarA_q1 {K M d : ℕ} (h3 : d % 3 ≠ 0) (h2d : M < 2 * d) (hdM : d < M) :
    (Ebar K M d : ℝ) ≤ 2 * M - 1 / 3 * d + 1 ∧ (Ebar K M d : ℝ) ≤ 3 * M - 5 / 3 * d + 2 := by
  have a := EbarA_q1_nat (K := K) h3 h2d hdM 2 1 (Or.inl ⟨rfl, rfl⟩)
  have b := EbarA_q1_nat (K := K) h3 h2d hdM 3 2 (Or.inr ⟨rfl, rfl⟩)
  have ht : d ≤ 3 * ((d - 1) / 3) + 3 := by omega
  have a' : ((Ebar K M d + 1 * ((d - 1) / 3) : ℕ) : ℝ) ≤ ((2 * (M - d) + 2 * d : ℕ) : ℝ) := by exact_mod_cast a
  have b' : ((Ebar K M d + 2 * ((d - 1) / 3) : ℕ) : ℝ) ≤ ((3 * (M - d) + 2 * d : ℕ) : ℝ) := by exact_mod_cast b
  have t' : ((d : ℕ) : ℝ) ≤ ((3 * ((d - 1) / 3) + 3 : ℕ) : ℝ) := by exact_mod_cast ht
  push_cast [Nat.cast_sub hdM.le] at a' b' t'
  constructor <;> linarith

theorem EbarA_big {K M d : ℕ} (hd : 1 ≤ d) (h3 : d % 3 ≠ 0) (hdM : M ≤ d) :
    3 * Ebar K M d + 2 * d ≤ 6 * M + 6 ∨ 3 * M < d ∧ Ebar K M d = 0 := by
  rw [Ebar_A_big hd h3 hdM]
  omega

theorem EbarA_big_real {K M d : ℕ} (hd : 1 ≤ d) (h3 : d % 3 ≠ 0) (hdM : M ≤ d) (hd3 : d ≤ 3 * M) :
    (Ebar K M d : ℝ) ≤ 2 * M - 2 / 3 * d + 2 := by
  have h : 3 * Ebar K M d + 2 * d ≤ 6 * M + 6 := by
    rcases EbarA_big (K := K) hd h3 hdM with h | h
    · exact h
    · omega
  have h' : ((3 * Ebar K M d + 2 * d : ℕ) : ℝ) ≤ ((6 * M + 6 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem EbarA_zero {K M d : ℕ} (h3 : d % 3 ≠ 0) (hd3 : 3 * M < d) : Ebar K M d = 0 := by
  rw [Ebar_A_big (by omega) h3 (by omega)]; omega

/-! ### Case B -/

/-- The cluster part `W_B(e)` of `Ē(3e)`. -/
def WB (M e : ℕ) : ℕ := if e + 1 ≤ M then ∑ l ∈ Icc 1 e, cB (clusterSize M e l) else 0

/-- The rank part `ρ_e = (2K − M − e − 1)₊`. -/
def rhoB (K M e : ℕ) : ℕ := 2 * K - M - e - 1

theorem Ebar_three {K M e : ℕ} (he : 1 ≤ e) : Ebar K M (3 * e) = WB M e + rhoB K M e := by
  unfold Ebar WB rhoB cB
  rw [if_neg (by omega), if_neg (by omega), show 3 * e / 3 = e by omega]

theorem WB_le_nat {M q e : ℕ} (hq : 1 ≤ q) (h1 : M / (q + 1) < e) (h2 : e ≤ M / q) :
    WB M e ≤ M % e * cB (M / e + 1) + (e - M % e) * cB (M / e) := by
  obtain ⟨-, he, heM, -⟩ := div_eq_of_seg hq h1 h2
  unfold WB
  split_ifs
  · rw [sum_cluster cB he heM]
  · exact Nat.zero_le _

theorem WB_seg {M q e : ℕ} (hq : 1 ≤ q) (h1 : M / (q + 1) < e) (h2 : e ≤ M / q) :
    (WB M e : ℝ) ≤ M * ((cB (q + 1) : ℝ) - cB q) + e * (((q : ℝ) + 1) * cB q - q * cB (q + 1)) := by
  obtain ⟨heq, he, heM, -⟩ := div_eq_of_seg hq h1 h2
  have h := WB_le_nat hq h1 h2
  have hc := chord_real cB he heM
  rw [heq] at hc h
  have : (WB M e : ℝ) ≤ ((M % e * cB (q + 1) + (e - M % e) * cB q : ℕ) : ℝ) := by exact_mod_cast h
  rw [hc] at this
  exact this

theorem WB_tail {M e : ℕ} (he : 1 ≤ e) : 4 * e * WB M e ≤ M ^ 2 := by
  unfold WB
  split_ifs with hM
  · have hpt : ∀ l ∈ Icc 1 e, 4 * cB (clusterSize M e l) * e ^ 2 ≤ M ^ 2 := by
      intro l _
      have hc := four_cB_le (clusterSize M e l)
      have hm : (clusterSize M e l - 1) * e ≤ M := by
        unfold clusterSize
        have := Nat.div_mul_le_self (M - l) e
        rw [Nat.add_sub_cancel]; omega
      have hsq : ((clusterSize M e l - 1) * e) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hm 2
      calc 4 * cB (clusterSize M e l) * e ^ 2 ≤ (clusterSize M e l - 1) ^ 2 * e ^ 2 :=
            Nat.mul_le_mul_right _ hc
        _ = ((clusterSize M e l - 1) * e) ^ 2 := by ring
        _ ≤ _ := hsq
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, ← Finset.sum_mul,
      ← Finset.mul_sum] at hs
    have h5 : e * (4 * e * ∑ l ∈ Icc 1 e, cB (clusterSize M e l)) ≤ e * M ^ 2 := by
      calc e * (4 * e * ∑ l ∈ Icc 1 e, cB (clusterSize M e l)) =
          4 * (∑ l ∈ Icc 1 e, cB (clusterSize M e l)) * e ^ 2 := by ring
        _ ≤ _ := hs
    exact Nat.le_of_mul_le_mul_left h5 (by omega)
  · simp

theorem WB_zero {M e : ℕ} (h2e : M < 2 * e) : WB M e = 0 := by
  unfold WB
  split_ifs with hM
  · refine Finset.sum_eq_zero fun l hl => ?_
    have hl' := mem_Icc.mp hl
    have h1 : clusterSize M e l ≤ 2 := by
      unfold clusterSize
      have : (M - l) / e < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    unfold cB
    have h2 : (clusterSize M e l - 1) ^ 2 ≤ 1 := by
      have : clusterSize M e l - 1 ≤ 1 := by omega
      calc (clusterSize M e l - 1) ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left this 2
        _ = 1 := by norm_num
    omega
  · rfl

theorem rho_le {K e : ℕ} (he : 8 * e ≤ 9 * K) : (rhoB K (Mk K) e : ℝ) ≤ 9 / 8 * K - e := by
  have h : 8 * rhoB K (Mk K) e + 8 * e ≤ 9 * K := by unfold rhoB Mk; omega
  have h' : ((8 * rhoB K (Mk K) e + 8 * e : ℕ) : ℝ) ≤ ((9 * K : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem rho_zero {K e : ℕ} (he : 9 * K / 8 < e) : rhoB K (Mk K) e = 0 := by
  unfold rhoB Mk; omega

/-! ### The number of factors: `d Ē(d) ≤ K² + 15 K d` -/

theorem Ebar_count {K M d : ℕ} (hK : 1 ≤ K) (hMK : M ≤ K) (hd : 1 ≤ d) :
    d * Ebar K M d ≤ K ^ 2 + 15 * K * d := by
  by_cases h3 : d % 3 = 0
  · obtain ⟨e, rfl⟩ : ∃ e, d = 3 * e := ⟨d / 3, by omega⟩
    rw [Ebar_three (by omega)]
    have hW := WB_tail (M := M) (e := e) (by omega)
    have hr : rhoB K M e ≤ 2 * K := by unfold rhoB; omega
    have hM2 : M ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hMK 2
    have h1 : 3 * e * rhoB K M e ≤ 3 * e * (2 * K) := Nat.mul_le_mul_left _ hr
    nlinarith
  · by_cases hdM : d < M
    · have h := EbarA_tail (K := K) hd h3 hdM
      have hdK : d ≤ K := by omega
      have : (M + 3 * d) ^ 2 ≤ K ^ 2 + 15 * K * d := by nlinarith
      nlinarith
    · have h : Ebar K M d ≤ 4 * K := by rw [Ebar_A_big hd h3 (by omega)]; omega
      have := Nat.mul_le_mul_left d h
      nlinarith

end QChi3.Cost
