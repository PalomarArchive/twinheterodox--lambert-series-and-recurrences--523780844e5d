module
public import MersenneShifts.Forcing

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

variable {s : ℕ} {u : ℕ → ℝ}

theorem initial_below (hs : 5 ≤ s) {x : ℝ} (hx : x ≤ ordinary (s-1)) (h : Admissible x u) :
    ∀ j ≤ s, remaining u j = x ∧ (j < s → u j = 0) := by
  intro j
  induction j with
  | zero =>
    refine fun _ => ⟨?_,fun _ => ?_⟩
    · simpa [remaining] using h.1.2.2.tsum_eq
    · rcases h.1.1 0 with he | ⟨hl,hr⟩
      · exact he
      · norm_num at hr
        linarith
  | succ j ih =>
    intro hj
    obtain ⟨hr,hj0⟩ := ih (by omega)
    have he := unfold_sum h j
    rw [hr,hj0 hj,show value j 0 = 0 by simp [value], zero_add] at he
    refine ⟨he.symm, fun hj' => (must_skip h ?_).1⟩
    rw [← he]
    apply le_trans hx
    unfold ordinary
    exact one_div_le_one_div_of_le (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
      (sub_le_sub (pow_le_pow_right₀ (by norm_num) (by omega)) le_rfl)

theorem initial (hs : 5 ≤ s) (h : Admissible (forced s) u) :
    ∀ j ≤ s, remaining u j = forced s ∧ (j < s → u j = 0) :=
  initial_below hs (chain_sum hs).2.2 h

theorem scale_ge (hs : 5 ≤ s) (k : ℕ) : 5 ≤ 2^k*s :=
  hs.trans (Nat.le_mul_of_pos_left s (by positivity))

theorem aligned (hs : 5 ≤ s) (h : Admissible (forced s) u) (k : ℕ) :
    remaining u (2^k*s) = forced (2^k*s) := by
  induction k with
  | zero => simpa using (initial hs h s le_rfl).1
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (next_forced h (scale_ge hs k) ih).2

theorem block_comparison (hs : 5 ≤ s) (h : Admissible (forced s) u)
    {v : ℕ → ℝ} (hv : Admissible (forced s) v) (j k : ℕ) (hj : j < 2^k*s) :
    u j = v j ∧ (u j = 4 → ∃ r : ℕ, j = 2^r*s) := by
  induction k with
  | zero =>
    simp only [pow_zero,one_mul] at hj
    rw [(initial hs h j hj.le).2 hj, (initial hs hv j hj.le).2 hj]
    norm_num
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hj
    rcases lt_trichotomy j (2^k*s) with hl|he|hg
    · exact ih hl
    · rw [he,first_forced h (scale_ge hs k) (aligned hs h k),
        first_forced hv (scale_ge hs k) (aligned hs hv k)]
      exact ⟨rfl,fun _ => ⟨k,rfl⟩⟩
    · by_cases hlast : j = 2*(2^k*s)-1
      · rw [hlast,(next_forced h (scale_ge hs k) (aligned hs h k)).1,
          (next_forced hv (scale_ge hs k) (aligned hs hv k)).1]
        norm_num
      · have hi := scale_ge hs k
        rw [(middle h hi (aligned hs h k) j hg.le (by omega)).2 hg,
          (middle hv hi (aligned hs hv k) j hg.le (by omega)).2 hg]
        norm_num

/-- Theorem 1(ii). Uniqueness includes all omissions and ordinary terms. -/
theorem unique_doubling (s : ℕ) (hs : 5 ≤ s) :
    ∃ x : ℝ, 2 * z s ≤ x ∧ x ≤ ordinary (s-1) ∧
      ∃ u : ℕ → ℝ, Admissible x u ∧ (∀ j, u j = 4 ↔ ∃ k : ℕ, j = 2^k*s) ∧
        ∀ v : ℕ → ℝ, Admissible x v → v = u := by
  obtain ⟨_,hl,hu⟩ := chain_sum hs
  have hx : forced s ≤ 1/8 := by
    have he := (ord_bounds (n := s-1) (by omega)).2
    rw [prev_z (by omega)] at he
    linarith [tiny_z hs]
  obtain ⟨u,he,hv,hd⟩ := doubling (tiny (by linarith [zp s]) hx) (b := 4) (by norm_num) le_rfl
  have ha : Admissible (forced s) u := by
    refine ⟨he,hv,fun i j hij hi hj => ?_⟩
    have := hd i j hij (by linarith) (by linarith)
    omega
  have big (j : ℕ) : j < 2^(Nat.log 2 j + 1)*s :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨forced s,hl,hu,u,ha,fun j => ⟨(block_comparison hs ha ha j _ (big j)).2,?_⟩,?_⟩
  · rintro ⟨k,rfl⟩
    exact first_forced ha (scale_ge hs k) (aligned hs ha k)
  · intro v h
    funext j
    exact (block_comparison hs h ha j _ (big j)).1

end MersenneShifts
