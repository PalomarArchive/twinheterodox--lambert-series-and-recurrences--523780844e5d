module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace FixedShifts

/-- The digit at position n selects exponent n+1. A change is allowed from exponent 3 on. -/
def weight (E : ℕ → Bool) (n : ℕ) : ℝ :=
  1 / (2^(n+1) - if 2 ≤ n ∧ E n then 2 else 1)

def digit (E D : ℕ → Bool) (n : ℕ) : ℝ := if D n then weight E n else 0

def subsum (E D : ℕ → Bool) : ℝ := ∑' n, digit E D n

-- Proofs

private theorem large (n : ℕ) : (2:ℝ) ≤ 2^(n+1) := by
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : 1 ≤ n+1)

private theorem lower (E : ℕ → Bool) (n : ℕ) :
    1 / ((2:ℝ)^(n+1) - 1) ≤ weight E n := by
  unfold weight
  split
  · rename_i h
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ n+1 by omega)
    exact one_div_le_one_div_of_le (by norm_num at hh; linarith) (by linarith)
  · exact le_rfl

private theorem pos (E : ℕ → Bool) (n : ℕ) : 0 < weight E n :=
  lt_of_lt_of_le (one_div_pos.mpr (by linarith [large n])) (lower E n)

private def major (n i : ℕ) : ℝ := (1/2:ℝ)^i * (1 / ((2:ℝ)^(n+1)-1) / 2)

private theorem bound (E : ℕ → Bool) (n i : ℕ) :
    weight E (i+(n+1)) ≤ major n i ∧
    (0 < i → weight E (i+(n+1)) < major n i) := by
  have h := large n
  have hi : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have he : (2:ℝ)^(i+(n+1)+1) = 2^i * 2^(n+1) * 2 := by rw [pow_succ, pow_add]
  have hm : major n i = 1 / ((2:ℝ)^i * (2^(n+1)-1) * 2) := by
    unfold major
    rw [div_pow, one_pow]
    field_simp
  have hp : 0 < (2:ℝ)^i * (2^(n+1)-1) * 2 :=
    mul_pos (mul_pos (by positivity) (by linarith)) (by norm_num)
  unfold weight
  rw [he, hm]
  constructor
  · apply one_div_le_one_div_of_le hp
    split <;> nlinarith
  · intro hpos
    have hi' : (1:ℝ) < 2^i := one_lt_pow₀ (by norm_num) hpos.ne'
    apply one_div_lt_one_div_of_lt hp
    split <;> nlinarith

private theorem major_sum (n : ℕ) : Summable (major n) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _

private theorem conv (E : ℕ → Bool) : Summable (weight E) :=
  (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
    (fun _ => (pos E _).le) (fun i => (bound E 0 i).1) (major_sum 0))

-- Target
/-- Even using every later term cannot compensate for skipping one. -/
theorem gap (E : ℕ → Bool) (n : ℕ) :
    (∑' i : ℕ, weight E (i+(n+1))) < weight E n := by
  have ht := (summable_nat_add_iff (n+1)).mpr (conv E)
  apply lt_of_lt_of_le (ht.tsum_lt_tsum (fun i => (bound E n i).1)
    ((bound E n 1).2 (by decide)) (major_sum n))
  unfold major
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  linarith [lower E n]

private theorem nonneg (E D : ℕ → Bool) (i : ℕ) : 0 ≤ digit E D i := by
  unfold digit
  split
  · exact (pos E _).le
  · exact le_rfl

private theorem le (E D : ℕ → Bool) (i : ℕ) : digit E D i ≤ weight E i := by
  unfold digit
  split
  · exact le_rfl
  · exact (pos E _).le

private theorem summ (E D : ℕ → Bool) : Summable (digit E D) :=
  Summable.of_nonneg_of_le (nonneg E D) (le E D) (conv E)

private theorem first (E D F : ℕ → Bool) (n : ℕ) (h : ∀ j < n, D j = F j)
    (ha : D n = false) (hb : F n = true) : subsum E D < subsum E F := by
  have a := (summable_nat_add_iff (n+1)).mpr (summ E D)
  have b := (summable_nat_add_iff (n+1)).mpr (conv E)
  have small := lt_of_le_of_lt (a.tsum_le_tsum (fun i => le E D _) b) (gap E n)
  have big : 0 ≤ ∑' i, digit E F (i+(n+1)) := tsum_nonneg (fun _ => nonneg E F _)
  have eq : ∑ j ∈ Finset.range n, digit E D j = ∑ j ∈ Finset.range n, digit E F j :=
    Finset.sum_congr rfl fun j hj => by simp only [digit,h j (Finset.mem_range.mp hj)]
  unfold subsum
  rw [← (summ E D).sum_add_tsum_nat_add (n+1), ← (summ E F).sum_add_tsum_nat_add (n+1),
    Finset.sum_range_succ, Finset.sum_range_succ, eq,
    show digit E D n = 0 by simp [digit,ha], show digit E F n = weight E n by simp [digit,hb]]
  linarith

-- Target
/-- Uniqueness among all finite or infinite selections. -/
theorem unique (E : ℕ → Bool) : Function.Injective (subsum E) := by
  intro D F heq
  by_contra h
  have hx : ∃ n, D n ≠ F n := Function.ne_iff.mp h
  let n := Nat.find hx
  have diff : D n ≠ F n := Nat.find_spec hx
  have same : ∀ j < n, D j = F j := fun _ hj => not_not.mp (Nat.find_min hx hj)
  cases a : D n <;> cases b : F n
  · exact diff (a.trans b.symm)
  · exact (first E D F n same a b).ne heq
  · exact (first E F D n (fun j hj => (same j hj).symm) b a).ne heq.symm
  · exact diff (a.trans b.symm)

private theorem cont (E : ℕ → Bool) : Continuous (subsum E) := by
  apply continuous_tsum (f := fun i D => digit E D i) _ (conv E)
  · intro i D
    rw [Real.norm_eq_abs, abs_of_nonneg (nonneg E D i)]
    exact le E D i
  · intro i
    exact (continuous_of_discreteTopology
      (f := fun b : Bool => if b then weight E i else 0)).comp (continuous_apply i)

private theorem avoid (E : ℕ → Bool) (m : ℕ) {a b : ℝ} (h : a < b) :
    ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Set.Ioo a b ∧
      ∀ x ∈ Set.Ioo u v, ∀ D, subsum E D ≠ x / 2^m := by
  let g : (ℕ → Bool) → ℝ := fun D => subsum E D * 2^m
  have hg : Topology.IsClosedEmbedding g :=
    ((cont E).mul continuous_const).isClosedEmbedding
      (fun _ _ e => unique E (mul_right_cancel₀ (by positivity : (2:ℝ)^m ≠ 0) e))
  have hd : IsTotallyDisconnected (Set.range g) :=
    hg.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  have hn : (Set.Ioo a b ∩ (Set.range g)ᶜ).Nonempty := by
    by_contra hempty
    have sub : Set.Ioo a b ⊆ Set.range g := fun x hx => by
      by_contra hmiss
      exact hempty ⟨x,hx,hmiss⟩
    obtain ⟨x,hx,hx'⟩ := exists_between h
    obtain ⟨y,hy,hy'⟩ := exists_between hx'
    exact hy.ne (hd _ sub isPreconnected_Ioo ⟨hx,hx'⟩ ⟨hx.trans hy,hy'⟩)
  obtain ⟨u,v,huv,hsub⟩ := (isOpen_Ioo.inter hg.isClosed_range.isOpen_compl).exists_Ioo_subset hn
  refine ⟨u,v,huv,fun x hx => (hsub hx).1,?_⟩
  intro x hx D e
  exact (hsub hx).2 ⟨D,(eq_div_iff (by positivity : (2:ℝ)^m ≠ 0)).mp e⟩

-- Target
/-- Every open interval contains a rational missing the first N halvings, even counting m = 0. -/
theorem delay (E : ℕ → Bool) (N : ℕ) (a b : ℝ) (h : a < b) :
    ∃ x : ℚ, a < (x : ℝ) ∧ (x : ℝ) < b ∧
      ∀ m : ℕ, m ≤ N → ∀ D, subsum E D ≠ (x : ℝ) / 2^m := by
  induction N generalizing a b with
  | zero =>
    obtain ⟨u,v,huv,sub,skip⟩ := avoid E 0 h
    obtain ⟨x,hx⟩ := exists_rat_btwn huv
    exact ⟨x,(sub hx).1,(sub hx).2,fun m hm => by
      obtain rfl := Nat.eq_zero_of_le_zero hm
      exact skip x hx⟩
  | succ N ih =>
    obtain ⟨u,v,huv,sub,skip⟩ := avoid E (N+1) h
    obtain ⟨x,hx,hx',old⟩ := ih u v huv
    refine ⟨x,(sub ⟨hx,hx'⟩).1,(sub ⟨hx,hx'⟩).2,?_⟩
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with e|lt
    · subst m
      exact skip x ⟨hx,hx'⟩
    exact old m (by omega)

end FixedShifts
