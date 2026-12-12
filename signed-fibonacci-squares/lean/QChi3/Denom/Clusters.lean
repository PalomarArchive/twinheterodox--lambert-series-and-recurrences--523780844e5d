module

public import QChi3.Defs

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# Cluster combinatorics

Nodes `a ∈ [1, M]` are grouped into clusters by their residue modulo `e`. The cluster with
representative `c + 1` (`c < e`) is `{node e c i : i < csize M e c}`, `node e c i = c + 1 + e i`.
This file also matches the weights of the local argument with the frozen exponent `Ebar`.
New file (no uplift source).
-/

open Finset

namespace QChi3.Denom

/-- Size of the cluster `{a ≤ M : a ≡ c + 1 mod e}`, for `c < e`. -/
def csize (M e c : ℕ) : ℕ := (M + e - (c + 1)) / e

/-- The `i`-th element `c + 1 + e i` of the cluster with representative `c + 1`. -/
def node (e c i : ℕ) : ℕ := c + 1 + e * i

theorem lt_csize_iff {M e c i : ℕ} (he : 0 < e) (hc : c < e) :
    i < csize M e c ↔ node e c i ≤ M := by
  unfold csize node
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le he]
  have h1 : (i + 1) * e = e * i + e := by ring
  rw [h1]
  generalize e * i = t
  omega

theorem node_mem {M e c i : ℕ} (he : 0 < e) (hc : c < e) (hi : i < csize M e c) :
    node e c i ∈ Icc 1 M :=
  mem_Icc.mpr ⟨by unfold node; omega, (lt_csize_iff he hc).mp hi⟩

theorem node_sub_one_mod {e c i : ℕ} (hc : c < e) : (node e c i - 1) % e = c := by
  unfold node
  rw [show c + 1 + e * i - 1 = c + e * i by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hc]

theorem node_sub_one_div {e c i : ℕ} (hc : c < e) : (node e c i - 1) / e = i := by
  have he : 0 < e := by omega
  unfold node
  rw [show c + 1 + e * i - 1 = c + e * i by omega, Nat.add_mul_div_left _ _ he,
    Nat.div_eq_of_lt hc, zero_add]

theorem node_of_pos {e a : ℕ} (_he : 0 < e) (ha : 1 ≤ a) :
    node e ((a - 1) % e) ((a - 1) / e) = a := by
  unfold node
  have := Nat.mod_add_div (a - 1) e
  omega

theorem node_mod {e c i : ℕ} : node e c i % e = (c + 1) % e := by
  unfold node
  rw [Nat.add_mul_mod_self_left]

theorem rep_mod_inj {e c c' : ℕ} (hc : c < e) (hc' : c' < e)
    (h : (c + 1) % e = (c' + 1) % e) : c = c' := by
  have h1 : (c + 1) ≡ (c' + 1) [MOD e] := h
  have h2 : c ≡ c' [MOD e] := Nat.ModEq.add_right_cancel' 1 h1
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h2

/-- The residue modulo `e` of a positive node determines its cluster. -/
theorem mod_eq_rep_iff {e a c : ℕ} (hc : c < e) (ha : 1 ≤ a) :
    a % e = (c + 1) % e ↔ (a - 1) % e = c := by
  have he : 0 < e := by omega
  constructor
  · intro h
    have hn := node_of_pos he ha
    rw [← hn, node_mod] at h
    exact rep_mod_inj (Nat.mod_lt _ he) hc h
  · intro h
    rw [← node_of_pos he ha, node_mod, h]

/-- Products over `[1, M]` regroup into clusters. -/
@[to_additive /-- Sums over `[1, M]` regroup into clusters. -/]
theorem prod_Icc_eq_prod_clusters {β : Type*} [CommMonoid β] {M e : ℕ} (he : 0 < e)
    (f : ℕ → β) :
    ∏ a ∈ Icc 1 M, f a = ∏ c : Fin e, ∏ i ∈ range (csize M e c), f (node e c i) := by
  rw [Finset.prod_sigma']
  refine Finset.prod_nbij' (fun a => (⟨⟨(a - 1) % e, Nat.mod_lt _ he⟩, (a - 1) / e⟩ :
      Σ _ : Fin e, ℕ)) (fun x => node e x.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have ha' := mem_Icc.mp ha
    simp only [mem_sigma, mem_univ, mem_range, true_and]
    rw [lt_csize_iff he (Nat.mod_lt _ he), node_of_pos he ha'.1]
    exact ha'.2
  · intro x hx
    simp only [mem_sigma, mem_univ, mem_range, true_and] at hx
    exact node_mem he x.1.isLt hx
  · intro a ha
    exact node_of_pos he (mem_Icc.mp ha).1
  · intro x _
    obtain ⟨c, i⟩ := x
    simp only [node_sub_one_mod c.isLt, node_sub_one_div c.isLt]
  · intro a ha
    simp only
    rw [node_of_pos he (mem_Icc.mp ha).1]

theorem sum_csize {M e : ℕ} (he : 0 < e) : ∑ c : Fin e, csize M e c = M := by
  have h := sum_Icc_eq_sum_clusters (β := ℕ) (M := M) he (fun _ => 1)
  simp only [sum_const, card_range, Nat.card_Icc, smul_eq_mul, mul_one,
    Nat.add_sub_cancel] at h
  exact h.symm

/-- Elements of `[1, M]` in the residue class of `c + 1` are nodes of cluster `c`. -/
theorem mem_cluster {M e c a : ℕ} (hc : c < e) (ha : a ∈ Icc 1 M)
    (hmod : a % e = (c + 1) % e) :
    a = node e c ((a - 1) / e) ∧ (a - 1) / e < csize M e c := by
  have he : 0 < e := by omega
  have ha' := mem_Icc.mp ha
  have hcl : (a - 1) % e = c := (mod_eq_rep_iff hc ha'.1).mp hmod
  have hn := node_of_pos he ha'.1
  rw [hcl] at hn
  refine ⟨hn.symm, ?_⟩
  rw [lt_csize_iff he hc, hn]
  exact ha'.2

theorem card_sameClass_le {M e c : ℕ} (hc : c < e) :
    ((Icc 1 M).filter (fun a => a % e = (c + 1) % e)).card ≤ csize M e c := by
  have hsub : (Icc 1 M).filter (fun a => a % e = (c + 1) % e) ⊆
      (range (csize M e c)).image (node e c) := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
    obtain ⟨h1, h2⟩ := mem_cluster hc ha1 ha2
    exact mem_image.mpr ⟨(a - 1) / e, mem_range.mpr h2, h1.symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-! ### Sums of the local weights against `Ebar` -/

theorem csize_eq_clusterSize {M e c : ℕ} (he : 0 < e) (hcM : c + 1 ≤ M) :
    csize M e c = clusterSize M e (c + 1) := by
  unfold csize clusterSize
  rw [show M + e - (c + 1) = (M - (c + 1)) + e by omega, Nat.add_div_right _ he]

theorem csize_le_one {M e c : ℕ} (he : 0 < e) (hMe : M ≤ e) : csize M e c ≤ 1 := by
  unfold csize
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul he).mpr (by omega))

theorem csize_eq_zero {M e c : ℕ} (he : 0 < e) (hMc : M < c + 1) : csize M e c = 0 := by
  unfold csize
  apply Nat.div_eq_of_lt
  omega

theorem csize_eq_one {M e c : ℕ} (hMe : M ≤ e) (hcM : c + 1 ≤ M) : csize M e c = 1 := by
  unfold csize
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Case B cluster cost: `Σ_{j<m} (m − 2 − 2j) = ⌊(m − 1)²/4⌋`. -/
theorem sq_div_four_step (p : ℕ) : (p + 2) ^ 2 / 4 = p ^ 2 / 4 + (p + 1) := by
  rw [show (p + 2) ^ 2 = p ^ 2 + (p + 1) * 4 by ring, Nat.add_mul_div_right _ _ (by norm_num)]

theorem sum_weightB (m : ℕ) : ∑ j ∈ range m, (m - 2 - 2 * j) = (m - 1) ^ 2 / 4 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have h := ih n (by omega)
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have h2 : ∑ j ∈ range n, (n + 2 - 2 - 2 * (j + 1)) = ∑ j ∈ range n, (n - 2 - 2 * j) := by
        apply sum_congr rfl
        intro j _
        omega
      rw [h2, h]
      have h3 : n + 2 - 2 - 2 * (n + 1) = 0 := by omega
      rw [h3]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
        rw [show p + 1 + 2 - 1 = p + 2 by omega, show p + 1 - 1 = p by omega,
          sq_div_four_step]
        omega

theorem sum_fin_succ_eq_sum_Icc (e : ℕ) (f : ℕ → ℕ) :
    ∑ c : Fin e, f (c + 1) = ∑ l ∈ Icc 1 e, f l := by
  rw [Fin.sum_univ_eq_sum_range (fun c => f (c + 1)) e]
  induction e with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- Case B: the cluster part of `Ebar` is `Σ_c ⌊(m_c − 1)²/4⌋`. -/
theorem clusterCostB_eq {M e : ℕ} (he : 0 < e) :
    (∑ c : Fin e, ∑ j ∈ range (csize M e c), (csize M e c - 2 - 2 * j)) =
      (if e + 1 ≤ M then ∑ l ∈ Icc 1 e, (clusterSize M e l - 1) ^ 2 / 4 else 0) := by
  simp_rw [sum_weightB]
  split_ifs with hM
  · rw [← sum_fin_succ_eq_sum_Icc e (fun l => (clusterSize M e l - 1) ^ 2 / 4)]
    apply sum_congr rfl
    intro c _
    rw [csize_eq_clusterSize he (by have := c.isLt; omega)]
  · apply sum_eq_zero
    intro c _
    have h1 := csize_le_one (M := M) (c := c) he (by omega)
    interval_cases (csize M e c) <;> simp

/-- Case A weights: `γ_{l,j}` of [P] §5 for the cluster with representative `c + 1`. -/
def wA (d M c j : ℕ) : ℕ := gammaA d M (c + 1) j

theorem sum_icc_A1 (d M : ℕ) (hd : 0 < d) :
    ∑ l ∈ Icc 1 M, (if 3 * l < d then 0 else 2) = 2 * ((M + 1) - (d + 2) / 3) := by
  induction M with
  | zero => simp; omega
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    split_ifs with h <;> omega

/-- Case A: the weights sum to `Ebar` (both for `d ≥ M` and `d < M`). -/
theorem clusterCostA_eq {K M d : ℕ} (hd : 0 < d) (h3 : d % 3 ≠ 0) :
    (∑ c : Fin d, ∑ j ∈ range (csize M d c), wA d M c j) = Ebar K M d := by
  unfold Ebar
  rw [ite_eq_right (by omega), ite_eq_left h3]
  split_ifs with hMd
  · -- singleton clusters
    have hc (c : Fin d) : (∑ j ∈ range (csize M d c), wA d M c j) =
        if c.val + 1 ≤ M then (if 3 * (c.val + 1) < d then 0 else 2) else 0 := by
      have hdiv : (M - (c.val + 1)) / d = 0 := Nat.div_eq_of_lt (by omega)
      split_ifs with hcM h3c
      · rw [csize_eq_one hMd hcM]
        simp [wA, gammaA, clusterSize, hdiv, h3c]
      · rw [csize_eq_one hMd hcM]
        simp [wA, gammaA, clusterSize, hdiv, h3c]
      · rw [csize_eq_zero hd (by omega)]
        simp
    simp_rw [hc]
    rw [sum_fin_succ_eq_sum_Icc d (fun l => if l ≤ M then (if 3 * l < d then 0 else 2) else 0)]
    rw [← sum_icc_A1 d M hd]
    rw [← Finset.sum_filter]
    congr 1
    ext l
    simp only [mem_filter, mem_Icc]
    omega
  · rw [← sum_fin_succ_eq_sum_Icc d
      (fun l => ∑ j ∈ range (clusterSize M d l), gammaA d M l j)]
    apply sum_congr rfl
    intro c _
    rw [csize_eq_clusterSize hd (by have := c.isLt; omega)]
    rfl

/-- Pole-order bookkeeping for case A with half-integer weights scaled by `⌈·⌉`, `⌊·⌋`. -/
theorem weightA_entry {m j k : ℕ} (ex : Prop) [Decidable ex]
    (hne : ¬ (ex ∧ (j + 1 = m ∨ k + 1 = m))) :
    m + 1 ≤ ((if ex ∧ j + 1 = m then 0 else m + 1 - 2 * j) + 1) / 2 +
      (if ex ∧ k + 1 = m then 0 else m + 1 - 2 * k) / 2 + j + k := by
  have h1 : ¬ (ex ∧ j + 1 = m) := fun h => hne ⟨h.1, Or.inl h.2⟩
  have h2 : ¬ (ex ∧ k + 1 = m) := fun h => hne ⟨h.1, Or.inr h.2⟩
  rw [ite_eq_right h1, ite_eq_right h2]
  omega

theorem weightB_entry (m j k : ℕ) :
    m ≤ ((m - 2 - 2 * j) + 1) / 2 + (m - 2 - 2 * k) / 2 + j + k + 2 := by
  omega

end QChi3.Denom
