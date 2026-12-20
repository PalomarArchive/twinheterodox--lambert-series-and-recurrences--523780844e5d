module
public import ReciprocalMass.Harmonic

@[expose] public section
noncomputable section
namespace ReciprocalMass.Example
open Finset Real
open scoped Classical

def below (y : ℝ) := (Ico 1 ⌈y⌉₊).filter logBlocks

theorem mem_below {d : ℕ} {y : ℝ} :
    d ∈ below y ↔ (d:ℝ) < y ∧ logBlocks d := by
  simp only [below,mem_filter,mem_Ico,Nat.lt_ceil]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(composite d h.2).1.le,h.1⟩,h.2⟩⟩

theorem mono : Monotone below := by
  intro x y h d hd
  rw [mem_below] at hd ⊢
  exact ⟨hd.1.trans_le h,hd.2⟩

theorem start : below (exp 3) = ∅ := by
  ext d
  simp only [mem_below,notMem_empty,iff_false]
  rintro ⟨hd,h⟩
  have hp : 0 < d := by have := (composite d h).1; omega
  obtain ⟨k,hk,_,hl,_⟩ := h
  have := (log_lt_iff_lt_exp (show 0 < (d:ℝ) by positivity)).mpr hd
  linarith [show (3:ℝ) ≤ k by exact_mod_cast hk]

theorem split {k : ℕ} (hk : 3 ≤ k) {y : ℝ} (ha : exp k ≤ y) (hb : y ≤ exp (k+1)) :
    below y = below (exp k) ∪ slice k y := by
  have hp : 0 < k := by omega
  ext d
  rw [mem_union,mem_below,mem_below,mem_slice hp]
  by_cases h : (d:ℝ) < exp k
  · exact ⟨fun z => Or.inl ⟨h,z.2⟩,fun z => by
      rcases z with z|z
      · exact ⟨h.trans_le ha,z.2⟩
      · exact (h.not_ge z.2.1).elim⟩
  have he := le_of_not_gt h
  have hd := (exp_pos _).trans_le he
  have hl := (le_log_iff_exp_le hd).mpr he
  constructor
  · rintro ⟨hy,j,hj,hjd,h₁,h₂⟩
    have hu := (log_lt_iff_lt_exp hd).mpr (hy.trans_le hb)
    have je : j = k := by
      have a : j < k+1 := by exact_mod_cast h₁.trans_lt hu
      have b : k < j+1 := by exact_mod_cast hl.trans_lt h₂
      omega
    exact Or.inr ⟨je ▸ hjd,he,hy⟩
  · rintro (⟨ha,_⟩|⟨hv,_,hy⟩)
    · exact (h ha).elim
    exact ⟨hy,k,hk,hv,hl,(log_lt_iff_lt_exp hd).mpr (hy.trans_le hb)⟩

theorem separate {k : ℕ} (hk : 0 < k) (y : ℝ) :
    Disjoint (below (exp k)) (slice k y) := by
  rw [disjoint_left]
  exact fun _ hd h => (mem_below.mp hd).1.not_ge ((mem_slice hk).mp h).2.1

theorem sum_rows (f : ℕ → ℝ) {K : ℕ} (hK : 3 ≤ K) :
    ∑ d ∈ below (exp K), f d = ∑ k ∈ Ico 3 K, ∑ d ∈ row k, f d := by
  induction K, hK using Nat.le_induction with
  | base => simp [start]
  | succ k hk ih =>
    rw [Nat.cast_succ,split hk (by gcongr; linarith) le_rfl,
      sum_union (separate (by omega : 0 < k) _),ih,sum_Ico_succ_top hk]
    rfl

theorem sandwich {x : ℝ} (hx : 1 ≤ x) :
    below (exp ⌊log x⌋₊) ⊆ through logBlocks x ∧
    through logBlocks x ⊆ below (exp ↑(⌊log x⌋₊+1)) := by
  have hp := zero_lt_one.trans_le hx
  have ha := (le_log_iff_exp_le hp).mp (Nat.floor_le (log_nonneg hx))
  have hb := (log_lt_iff_lt_exp hp).mp (by exact_mod_cast Nat.lt_floor_add_one (log x) :
    log x < (↑(⌊log x⌋₊+1):ℝ))
  constructor
  · intro d hd
    obtain ⟨h,hb⟩ := mem_below.mp hd
    exact (mem_through hp.le).mpr ⟨(composite d hb).1.le,h.le.trans ha,hb⟩
  · intro d hd
    obtain ⟨_,h,hc⟩ := (mem_through hp.le).mp hd
    exact mem_below.mpr ⟨h.trans_lt hb,hc⟩

end ReciprocalMass.Example
