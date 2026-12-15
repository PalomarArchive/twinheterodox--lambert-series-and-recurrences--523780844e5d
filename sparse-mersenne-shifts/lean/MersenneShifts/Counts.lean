module
public import Mathlib.Data.Nat.Log
public import MersenneShifts.Slack
public import MersenneShifts.Doubling

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

theorem dyadic {u : ℕ → ℝ} {K : ℕ} (h0 : u 0 = 0)
    (h : ∀ i j, i ≤ j → j < 2*i → 1 < u i → 1 < u j → j-i < K) (X : ℕ) :
    count u X ≤ K * (Nat.log 2 X + 1) := by
  let S (n : ℕ) := (Finset.range n).filter (fun i => 1 < u i)
  have H : ∀ d : ℕ, (S (2^d)).card ≤ K*d := by
    intro d
    induction d with
    | zero => simp [S,h0]
    | succ d ih =>
      let T := (Finset.Ico (2^d) (2^(d+1))).filter (fun i => 1 < u i)
      have ht : T.card ≤ K := by
        by_cases he : T.Nonempty
        · let i := T.min' he
          obtain ⟨hil,hic⟩ := Finset.mem_filter.mp (T.min'_mem he)
          have hi : 2^d ≤ i := (Finset.mem_Ico.mp hil).1
          have hsub : T ⊆ Finset.Ico i (i+K) := by
            intro j hj
            have hij : i ≤ j := T.min'_le j hj
            obtain ⟨hjl,hjc⟩ := Finset.mem_filter.mp hj
            have hj' := (Finset.mem_Ico.mp hjl).2
            rw [pow_succ] at hj'
            have := h i j hij (by omega) hic hjc
            exact Finset.mem_Ico.mpr ⟨hij,by omega⟩
          simpa using Finset.card_le_card hsub
        · simp [Finset.not_nonempty_iff_eq_empty.mp he]
      have hsub : S (2^(d+1)) ⊆ S (2^d) ∪ T := by
        intro j hj
        simp only [S,T,Finset.mem_filter,Finset.mem_range,Finset.mem_union,Finset.mem_Ico] at *
        rcases lt_or_ge j (2^d) with hl|hl
        · exact Or.inl ⟨hl,hj.2⟩
        · exact Or.inr ⟨⟨hl,hj.1⟩,hj.2⟩
      rw [Nat.mul_succ]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ih ht))
  apply le_trans _ (H (Nat.log 2 X + 1))
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X)))

theorem sublinear (K m : ℕ) :
    ∀ᶠ X : ℕ in atTop, m * (K * (Nat.log 2 X + 1)) ≤ X := by
  have sq : ∀ d : ℕ, 5 ≤ d → d*(d+1) ≤ 2^d := by
    intro d h
    induction d,h using Nat.le_induction with
    | base => decide
    | succ d hd ih =>
      rw [pow_succ]
      nlinarith
  filter_upwards [eventually_ge_atTop (2 ^ (5+m*K))] with X h
  have hx : X ≠ 0 := by have : 0 < X := lt_of_lt_of_le (by positivity) h; omega
  have hd := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hx).mpr h
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : m*K ≤ Nat.log 2 X)).trans
    ((sq _ (by omega)).trans (Nat.pow_log_le_self _ hx))

/-- Section 4. The endpoint B = 3 still gives full coverage. -/
theorem endpoint {x : ℝ} (hx : 0 < x) (hs : x ≤ 1/8) :
    ∃ u : ℕ → ℝ, Expansion x u ∧ ∀ n, u n = 0 ∨ u n = 1 ∨ u n = 3 := by
  refine ⟨_, wide_construction (b := 3) le_rfl (by norm_num) hx hs, fun n => ?_⟩
  rcases options 3 x n with ho|⟨ho,_⟩|⟨ho,_⟩
  · exact Or.inl ho
  · exact Or.inr (Or.inl ho)
  · exact Or.inr (Or.inr ho)

/-- Theorem 2(i). K can be any integer at least 2/(min(B,4)−3). -/
theorem logarithmic {B : ℝ} (hB : 3 < B) {K : ℕ} (hK : 2 ≤ (K : ℝ) * (min B 4 - 3))
    {x : ℝ} (hx : 0 < x) (hs : x ≤ 1/8) :
    ∃ u : ℕ → ℝ, Expansion x u ∧ (∀ n, u n = 0 ∨ u n = 1 ∨ u n = min B 4) ∧
      ∀ X, count u X ≤ K * (Nat.log 2 X + 1) := by
  have lo : 3 < min B 4 := lt_min hB (by norm_num)
  have hi := min_le_right B (4:ℝ)
  refine ⟨_, wide_construction lo.le hi hx hs, fun n => ?_, fun X => dyadic rfl ?_ X⟩
  · rcases options (min B 4) x n with ho|⟨ho,_⟩|⟨ho,_⟩
    · exact Or.inl ho
    · exact Or.inr (Or.inl ho)
    · exact Or.inr (Or.inr ho)
  · intro i j hij hd hci hcj
    have h := run_bound lo.le hi hx hs hij hd hci hcj
    have he := lt_of_mul_lt_mul_right (h.trans_le hK) (sub_nonneg.mpr lo.le)
    exact_mod_cast he

/-- A single bound, uniform in the target. Multiplication by every natural number
expresses little-o without a division at X = 0. -/
def Uniform (B : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ F : ℕ → ℕ, (∀ m : ℕ, ∀ᶠ X in atTop, m * F X ≤ X) ∧
    ∀ x : ℝ, 0 < x → x ≤ ε → ∃ u : ℕ → ℝ,
      Expansion x u ∧ (∀ n, u n ≤ B) ∧ ∀ X, count u X ≤ F X

/-- Theorem 2(i), allowing any real shift between 1 and B. -/
theorem sparse_threshold {B : ℝ} (_hB : 1 ≤ B) : Uniform B ↔ 3 < B := by
  constructor
  · rintro ⟨ε,he,F,hF,h⟩
    by_contra! hc
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hF 5)
    obtain ⟨M,hM⟩ := eventually_atTop.1 (small_gap he)
    let k := 5+N+M
    obtain ⟨hp,hs⟩ := hM (3*k) (by unfold k; omega)
    obtain ⟨u,hu,cap,hc'⟩ := h _ hp hs
    have hh := force_block (k := k) (by unfold k; omega) hu (fun i => (cap i).trans hc)
    have := hN (4*k) (by unfold k; omega)
    specialize hc' (4*k)
    unfold k at *
    omega
  · intro hl
    have hp : 0 < min B 4 - 3 := sub_pos.mpr (lt_min hl (by norm_num))
    obtain ⟨K,hK⟩ := exists_nat_gt (2 / (min B 4 - 3))
    refine ⟨1/8,by norm_num,fun X => K * (Nat.log 2 X + 1),sublinear K,?_⟩
    intro x hx hs
    obtain ⟨u,hu,hd,hc⟩ := logarithmic hl ((div_lt_iff₀ hp).mp hK).le hx hs
    refine ⟨u,hu,fun n => ?_,hc⟩
    rcases hd n with he|he|he
    · linarith
    · linarith
    · rw [he]
      exact min_le_left _ _

end MersenneShifts
