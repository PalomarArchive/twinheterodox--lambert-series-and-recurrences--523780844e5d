module
public import MersenneShifts.Advance
public import MersenneShifts.Blocks
public import MersenneShifts.Correction
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

variable {x : ℝ} {u v : Word} {m n t : ℕ}

def standard (u : Word) (m : ℕ) (i : ℕ) :=
  if i ≤ m then u i else if i = m+1 then 0 else if i = m+2 then 4 else 1

theorem keep (u : Word) (m : ℕ) : ∀ i ≤ m, standard u m i = u i := by
  intro i hi
  simp [standard,hi]

theorem stdCost (u : Word) (m n : ℕ) :
    count (standard u m) n ≤ count u m + 1 := by
  let S := (Finset.range (m+1)).filter (fun i => 1 < u i)
  apply le_trans _ (show (insert (m+2) S).card ≤ S.card + 1 from Finset.card_insert_le _ _)
  apply Finset.card_le_card
  intro i hi
  have hc := (Finset.mem_filter.mp hi).2
  by_cases h : i ≤ m
  · rw [keep u m i h] at hc
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hc⟩)
  by_cases e : i = m+2
  · exact e.symm ▸ Finset.mem_insert_self _ _
  · unfold standard at hc; split_ifs at hc <;> first | linarith

theorem stdTotal (u : Word) (hm : 4 ≤ m) (hn : m+2 ≤ n) :
    totalAt (standard u m) n + tail n =
      totalAt u m + tail (m+1) + 3 * gainFactor (m+2) * z (m+2)^2 := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [step_total,step_total,agree_total (keep u m),
      show standard u m (m+1) = 0 by simp [standard],
      show standard u m (m+2) = 4 by simp [standard, show ¬m+2 ≤ m by omega],
      show value (m+1) 0 = 0 by simp [value],(four (by omega : 5 ≤ m+2)).2,
      tailStep (m+1)]
    ring
  | succ n hn ih =>
    rw [step_total,show standard u m (n+1) = 1 by
      unfold standard; split_ifs <;> first | omega | rfl,
      show value (n+1) 1 = ordinary (n+1) by simp [value,ordinary]]
    rw [tailStep n] at ih
    linarith

theorem standard_room (hm : 4 ≤ m)
    (hl : tail (m+1) < x - totalAt u m) (hh : x - totalAt u m ≤ ordinary (m+1)) :
    z (2*(m+1))/16 < x - totalAt (standard u m) (2*(m+1)) ∧
    x - totalAt (standard u m) (2*(m+1)) ≤ tail (2*(m+1)) := by
  have he := stdTotal u hm (by omega : m+2 ≤ 2*(m+1))
  have hz := (tail_bounds (2*(m+1))).1
  have hf := mul_le_mul_of_nonneg_right (factor_bounds (by omega : 5 ≤ m+2)).2 (sq_nonneg (z (m+2)))
  have hs := (cost (by omega : 4 ≤ m+1) (by norm_num : (11:ℝ)/3 ≤ 4) le_rfl).1
  rw [(four (by omega : 5 ≤ m+2)).2] at hs
  constructor
  · rw [double_z] at hz ⊢
    rw [zs (m+1)] at hf he
    linarith [sq_nonneg (z (m+1)^2)]
  · rw [tailStep (m+1)] at he
    linarith

theorem standard_ready (hu : Ready x u m) (hm : 4 ≤ m)
    (hl : tail (m+1) < x - totalAt u m) (hh : x - totalAt u m ≤ ordinary (m+1)) :
    Ready x (standard u m) (2*(m+1)) := by
  have hc (j : ℕ) (hj : m < j) (hj' : 1 < standard u m j) : j = m+2 := by
    unfold standard at hj'
    split_ifs at hj' <;> first | omega | linarith
  obtain ⟨hp,hr⟩ := standard_room hm hl hh
  refine ⟨?_,?_,?_,?_,by linarith [zp (2*(m+1))],hr⟩
  · intro i _
    by_cases hi : i ≤ m
    · rw [keep _ _ _ hi]; exact hu.valid _ hi
    have h2 : (2:ℝ)^4 ≤ 2^i := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold standard
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨by norm_num,by linarith⟩
  · intro i _
    by_cases hi : i ≤ m
    · rw [keep _ _ _ hi]; exact hu.alphabet _ hi
    unfold standard
    split_ifs <;> simp_all only [true_or,or_true]
  · intro i j hij _ hi hj
    by_cases hjm : j ≤ m
    · rw [keep _ _ _ hjm] at hj
      rw [keep _ _ _ (hij.le.trans hjm)] at hi
      exact hu.spaced i j hij hjm hi hj
    have hje := hc j (by omega) hj
    by_cases him : i ≤ m
    · rw [keep _ _ _ him] at hi
      have := hu.legal i him hi
      omega
    · have := hc i (by omega) hi
      omega
  · intro i _ hi
    by_cases him : i ≤ m
    · omega
    have := hc i (by omega) hi
    omega

end MersenneShifts.Stages
