module
public import MersenneShifts.StageCount
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

abbrev Word := ℕ → ℝ

def totalAt (u : Word) (n : ℕ) := ∑ i ∈ Finset.range (n+1), value i (u i)

structure Ready (x : ℝ) (u : Word) (n : ℕ) : Prop where
  valid : ∀ i ≤ n, u i = 0 ∨ (1 ≤ u i ∧ u i < 2 ^ i)
  alphabet : ∀ i ≤ n, u i = 0 ∨ u i = 1 ∨ u i = 4
  spaced : ∀ i j : ℕ, i < j → j ≤ n → 1 < u i → 1 < u j → 2*i ≤ j+2
  legal : ∀ i ≤ n, 1 < u i → 2*i ≤ n+4
  positive : totalAt u n < x
  room : x - totalAt u n ≤ tail n

structure Next (C : ℕ) (u v : Word) (m n : ℕ) : Prop where
  larger : m < n
  growth : grows m n
  same : ∀ i ≤ m, v i = u i
  cost : count v n ≤ count u m + C

theorem step_total (u : Word) (n : ℕ) : totalAt u (n+1) = totalAt u n + value (n+1) (u (n+1)) :=
  Finset.sum_range_succ _ _

theorem base {x : ℝ} (hx : Target x) {N : ℕ} (hn : 4 ≤ N) :
    ∃ u m, N ≤ m ∧ m ≤ 2*N ∧ Ready x u m := by
  let u := sequence x (policy 4 x)
  have hs : Doubles u := spacing (by norm_num) le_rfl hx
  obtain ⟨m,hN,hm,hi⟩ : ∃ m, N ≤ m ∧ m ≤ 2*N ∧
      ∀ i ≤ m+1, 1 < u i → 2*i ≤ m+2 := by
    by_cases h : ∃ i ≤ N+1, 1 < u i ∧ N+2 < 2*i
    · obtain ⟨i,hi,hc,hg⟩ := h
      refine ⟨2*i-2,by omega,by omega,?_⟩
      intro j hj h1
      by_cases e : i < j
      · have := hs i j e hc h1; omega
      · omega
    · push Not at h
      exact ⟨N,le_rfl,by omega,h⟩
  have hm3 : 3 ≤ m := by omega
  have e : ∑ i ∈ Finset.range (m+1), value i (u i) = x - rest 4 x m := by
    suffices ∀ k, ∑ i ∈ Finset.range k, value i (u i) = x - residual x (policy 4 x) k from this _
    intro k
    induction k with
    | zero => simp [residual]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih,residual]
      unfold u sequence
      ring
  refine ⟨u,m,hN,hm,fun i _ => MersenneShifts.legal (by norm_num) le_rfl x i,?_,
    fun i j hij _ h1 h2 => (hs i j hij h1 h2).trans (by omega),?_,?_,?_⟩
  · intro i _
    rcases options 4 x i with h|⟨h,_⟩|⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact fun i h h1 => (hi i (by omega) h1).trans (by omega)
  · unfold totalAt
    rw [e]
    linarith [(fits (b:=4) (by norm_num) le_rfl hx m hm3).1]
  · unfold totalAt
    rw [e,sub_sub_cancel]
    by_contra! h
    have ht : 1 < u (m+1) := (change_iff (by norm_num : (1:ℝ) < 4) hm3).mpr h
    have := hi _ le_rfl ht
    omega

theorem full_sum {x : ℝ} {u : Word} {m : ℕ → ℕ} (hm : StrictMono m)
    (h : ∀ k, Ready x u (m k)) : Expansion x u := by
  have valid (i : ℕ) := (h i).valid i (hm.id_le i)
  have nonneg (i : ℕ) : 0 ≤ value i (u i) := by
    rcases valid i with hi|⟨_,hi⟩
    · simp [hi,value]
    · unfold value
      split
      · exact le_rfl
      · exact (one_div_pos.mpr (sub_pos.mpr hi)).le
  let f (n : ℕ) := ∑ i ∈ Finset.range n, value i (u i)
  have mono : Monotone f := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun i _ _ => nonneg i)
  have hf n : f n < x := (mono (show n ≤ m n+1 from (hm.id_le n).trans (Nat.le_succ _))).trans_lt (h n).positive
  have ht : Tendsto (fun k => f (m k+1)) atTop (𝓝 x) := by
    have hz := (zlim.comp hm.tendsto_atTop).const_mul 2
    have hb := hz.const_sub x
    simp only [mul_zero,sub_zero,Function.comp_def] at hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds
    · exact Eventually.of_forall (fun k => by
        change x - 2 * z (m k) ≤ totalAt u (m k)
        linarith [(h k).room,(tail_bounds (m k)).2])
    · exact Eventually.of_forall (fun k => (hf _).le)
  refine ⟨valid,?_,?_⟩
  · intro N
    obtain ⟨k,hk⟩ := (ht.eventually (lt_mem_nhds (hf N))).exists
    by_contra! hn
    have hf' : f (m k+1) ≤ f N := by
      by_cases hl : m k+1 ≤ N
      · exact mono hl
      apply le_of_eq
      symm
      exact Finset.sum_subset (Finset.range_mono (by omega : N ≤ m k+1))
        (fun i _ hi => by simp [hn i (by simpa using hi),value])
    exact hk.not_ge hf'
  · rw [hasSum_iff_tendsto_nat_of_nonneg nonneg]
    apply tendsto_atTop_isLUB mono
    refine ⟨?_,?_⟩
    · rintro _ ⟨n,rfl⟩
      exact (hf n).le
    · intro b hb
      exact le_of_tendsto ht (Eventually.of_forall fun k => hb (Set.mem_range_self _))

end MersenneShifts.Stages
