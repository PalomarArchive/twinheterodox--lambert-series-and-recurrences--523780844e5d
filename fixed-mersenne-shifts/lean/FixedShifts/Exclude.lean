module
public import FixedShifts.Conflicts

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset

variable {N q d x y U s : ℕ} {A : Finset ℕ}

def hits (N q d x : ℕ) :=
  (range N).filter (fun u => q < d ∧ d ∣ u+x)

theorem hits_size (d x : ℕ) (hq : 0 < q) (hn : q ≤ N) :
    #(hits N q d x) * q ≤ 2*N := by
  by_cases hd : q < d
  case neg => simp [hits,hd]
  have h : (#(hits N q d x):ℝ) ≤ (N:ℝ)/d + 1 :=
    class_size (hq.trans hd) (fun _ hu => mem_range.mp (mem_filter.mp hu).1)
      (fun _ hu _ hv => same_class x (mem_filter.mp hu).2.2 (mem_filter.mp hv).2.2)
  have h' : (#(hits N q d x):ℝ) * q ≤ 2*N := by
    refine (mul_le_mul_of_nonneg_right (h.trans (add_le_add_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (show (q:ℝ) ≤ d from Nat.cast_le.mpr hd.le)) _)) (Nat.cast_nonneg _)).trans ?_
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith [Nat.cast_le (α:=ℝ) |>.mpr hn]
  exact_mod_cast h'

theorem union_times {α : Type} (D : Finset α) (f : α → Finset ℕ)
    {b : ℕ} (h : ∀ i ∈ D, #(f i)*q ≤ b) :
    #(D.biUnion f)*q ≤ #D*b := by
  refine (Nat.mul_le_mul_right q card_biUnion_le).trans ?_
  rw [sum_mul]
  exact (sum_le_sum h).trans_eq (by simp)

def discard (N q s : ℕ) (A : Finset ℕ) :=
  (range s).biUnion fun x =>
    ((range s).biUnion fun y => internal N q x y) ∪ (A.biUnion fun d => hits N q d x)

def factor (s a : ℕ) := s*(s*3+a*2)

theorem discard_count (s : ℕ) (A : Finset ℕ) (hq : 0 < q) (hn : q ≤ N) :
    #(discard N q s A)*q ≤ factor s #A * N := by
  unfold discard factor
  rw [mul_assoc,add_mul,mul_assoc s 3,mul_assoc #A 2]
  conv_rhs => rw [← card_range s]
  refine union_times _ _ fun x _ => ?_
  refine (Nat.mul_le_mul_right q (card_union_le _ _)).trans ?_
  rw [add_mul]
  exact Nat.add_le_add (union_times _ _ (fun _ _ => internal_size _ _ _ hq))
    (union_times _ _ (fun _ _ => hits_size _ _ hq hn))

structure Safe (q s U : ℕ) (A : Finset ℕ) : Prop where
  past : ∀ x < s, ∀ d ∈ A, q < d → ¬ d ∣ U+x
  self : ∀ x < s, ∀ y < s, ∀ d, q < d → d ∣ U+x → q < (U+x)/d → ¬ d-1 ∣ U+y

theorem safe_outside (hq : 0 < q) (hs : s ≤ N) (hu : U < N)
    (ha : U ∉ discard N q s A) : Safe q s U A := by
  constructor
  · intro x hx d hd hq' he
    exact ha (mem_biUnion.mpr ⟨x,mem_range.mpr hx,mem_union_right _
      (mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨mem_range.mpr hu,hq',he⟩⟩)⟩)
  intro x hx y hy d hd hv hj he
  exact ha (mem_biUnion.mpr ⟨x,mem_range.mpr hx,mem_union_left _
    (mem_biUnion.mpr ⟨y,mem_range.mpr hy,
      internal_mem hu (hx.le.trans hs) hq hd hv hj he⟩)⟩)

theorem safe_choice {b : ℕ} {D : Finset ℕ} (hq : 0 < q) (hn : q ≤ N)
    (hs : s ≤ N) (hr : factor s #A * b < q) (h : N ≤ b*#D)
    (hu : ∀ u ∈ D, u < N) : ∃ u ∈ D, Safe q s u A := by
  have nsub : ¬ D ⊆ discard N q s A := by
    intro hsub
    have ht := (Nat.mul_le_mul_right q (card_le_card hsub)).trans
      (discard_count s A hq hn)
    have ne : 0 < #D := Nat.pos_of_mul_pos_left ((hq.trans_le hn).trans_le h)
    have hm := ht.trans (Nat.mul_le_mul_left _ h)
    rw [← mul_assoc,mul_comm #D] at hm
    exact (Nat.mul_lt_mul_of_pos_right hr ne).not_ge hm
  obtain ⟨u,hu',he⟩ := not_subset.mp nsub
  exact ⟨u,hu',safe_outside hq hs (hu u hu') he⟩

end FixedShifts.Screen
