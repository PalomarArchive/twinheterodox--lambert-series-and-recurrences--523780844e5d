module
public import FixedShifts.Smooth

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset

def marks (k U : ℕ) :=
  (range (size k)).biUnion fun x => (U+x).divisors

def changes (k i U : ℕ) :=
  (range (size k)).biUnion fun x =>
    if x = 0 then ∅ else
      (U+x).divisors.filter fun d => cut k i < d ∧ cut k i < (U+x)/d

def bans (k U : ℕ) :=
  let M := marks k U
  M ∪ (M.image (·+1)) ∪ (M.image (·-1))

variable {k i x d U W : ℕ}

theorem mark (hp : 0 < U) (hx : x < size k) (hd : d ∣ U+x) : d ∈ marks k U :=
  mem_biUnion.mpr ⟨x,mem_range.mpr hx,Nat.mem_divisors.mpr ⟨hd,by omega⟩⟩

theorem change (hp : 0 < U) (hx : x ∈ Ico 1 (size k)) (hd : d ∣ U+x)
    (h : cut k i < d) (ha : cut k i < (U+x)/d) : d ∈ changes k i U := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
  refine mem_biUnion.mpr ⟨x,mem_range.mpr h₂,?_⟩
  rw [ite_eq_right (by omega : x ≠ 0)]
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,by omega⟩,h,ha⟩

theorem changed (h : d ∈ changes k i U) : cut k i < d ∧
    ∃ x ∈ Ico 1 (size k), d ∣ U+x ∧ cut k i < (U+x)/d := by
  obtain ⟨x,hx,ha⟩ := mem_biUnion.mp h
  split at ha
  · simp at ha
  obtain ⟨hd,hh,hl⟩ := mem_filter.mp ha
  exact ⟨hh,x,mem_Ico.mpr ⟨by omega,mem_range.mp hx⟩,(Nat.mem_divisors.mp hd).1,hl⟩

theorem changed_mark (hp : 0 < U) (h : d ∈ changes k i U) : d ∈ marks k U := by
  obtain ⟨x,hx,hd,_⟩ := (changed h).2
  exact mark hp (mem_Ico.mp hx).2 hd

theorem protect (hs : size k ≤ cut k i) (hx : x < size k)
    (hv : d ∣ U+x) (ha : (U+x)/d ≤ cut k i) : d ∉ changes k i U := by
  intro h
  obtain ⟨hd,y,hy,he,hh⟩ := changed h
  have h' := (mem_Ico.mp hy).2
  have eq : x = y := by
    have hm := Nat.ModEq.add_left_cancel' U
      ((Nat.modEq_zero_iff_dvd.mpr hv).trans (Nat.modEq_zero_iff_dvd.mpr he).symm)
    exact hm.eq_of_lt_of_lt (by omega) (by omega)
  subst y
  omega

theorem changes_count (b : Block k i W U) :
    #(changes k i U) ≤ size k * firstBound k := by
  unfold changes
  conv_rhs => rw [← card_range (size k)]
  refine card_biUnion_le_card_mul _ _ _ fun x hx => ?_
  split
  · simp
  rename_i h
  have hu := b.initial x (mem_range.mp hx)
  rw [penalty,ite_eq_right h,one_mul] at hu
  exact (card_filter_le _ _).trans hu

theorem bans_count (b : Block k i W U) (hw : 0 < W) :
    #(bans k U) ≤ 3 * (size k * (W * firstBound k)) := by
  have h : #(marks k U) ≤ size k * (W * firstBound k) := by
    unfold marks
    conv_rhs => rw [← card_range (size k)]
    refine card_biUnion_le_card_mul _ _ _ fun x hx => ?_
    exact (b.initial x (mem_range.mp hx)).trans
      (Nat.mul_le_mul_right _ (by unfold penalty; split <;> omega))
  let M := marks k U
  have bound {S T : Finset ℕ} (hs : #S ≤ #M) (ht : #T ≤ #M) :
      #(M ∪ S ∪ T) ≤ 3 * (size k * (W * firstBound k)) := by
    have h' : #M ≤ size k * (W * firstBound k) := h
    have := card_union_le (M ∪ S) T
    have := card_union_le M S
    omega
  exact bound card_image_le card_image_le

end FixedShifts.Screen
