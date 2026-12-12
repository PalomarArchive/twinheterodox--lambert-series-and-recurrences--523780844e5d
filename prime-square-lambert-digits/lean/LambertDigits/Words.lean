module

public import LambertDigits.Events

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def leftEnd (b h m : ℕ) : ℝ := m / (b:ℝ)^h

def positions (b h m : ℕ) (y : ℝ) (N : ℕ) : ℝ :=
  ((range N).filter fun n => Int.fract ((b:ℝ)^n*y) ∈ Set.Ico (leftEnd b h m)
    (leftEnd b h (m+1))).card / (N:ℝ)

def probability (b : ℕ) (a : ℕ → ℤ) (h m : ℕ) : ℝ :=
  (law b a).real (arc (leftEnd b h m) (leftEnd b h (m+1)))

theorem word_bounds (b h m : ℕ) (hb : 2 ≤ b) (hm : m < b^h) :
    0 ≤ leftEnd b h m ∧ leftEnd b h m < leftEnd b h (m+1) ∧ leftEnd b h (m+1) ≤ 1 := by
  unfold leftEnd
  refine ⟨by positivity,div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self m)
    (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (b:ℝ)^h),one_mul]
  exact_mod_cast hm

theorem orbit_fract (b : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    orbit b a n = ((Int.fract ((b:ℝ)^n*value b a):ℝ):UnitAddCircle) := by
  rw [orbit,← AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_pow,AddCircle.coe_fract]

theorem position_eq (b : ℕ) (a : ℕ → ℤ) (h m : ℕ) (hb : 2 ≤ b) (hm : m < b^h) :
    positions b h m (value b a) =
      frequency b a (arc (leftEnd b h m) (leftEnd b h (m+1))) := by
  classical
  obtain ⟨hu,_,hv⟩ := word_bounds b h m hb hm
  funext N
  unfold positions frequency
  congr 3
  apply filter_congr
  intro n _
  rw [orbit_fract]
  constructor
  · exact fun h => ⟨_,h,rfl⟩
  rintro ⟨x,hx,he⟩
  have hi : x ∈ Set.Ico 0 (0+(1:ℝ)) := ⟨hu.trans hx.1,by rw [zero_add];exact hx.2.trans_le hv⟩
  have ht : Int.fract ((b:ℝ)^n*value b a) ∈ Set.Ico 0 (0+(1:ℝ)) :=
    ⟨Int.fract_nonneg _,by rw [zero_add];exact Int.fract_lt_one _⟩
  rwa [← (AddCircle.coe_eq_coe_iff_of_mem_Ico hi ht).mp he]

theorem block_limit (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) (h m : ℕ) (hm : m < b^h) :
    Tendsto (positions b h m (value b a)) atTop (nhds (probability b a h m)) := by
  rw [position_eq b a h m hb hm]
  exact frequency_arc b a hb ha hi _ _ (word_bounds _ _ _ hb hm).2.1

theorem positive_arc (b : ℕ) (a : ℕ → ℤ) (u v y : ℝ)
    (hs : (y:UnitAddCircle) ∈ (law b a).support) (hy : y ∈ Set.Ioo u v) :
    0 < (law b a).real (arc u v) := by
  have ht : arc u v ∈ nhds (y:UnitAddCircle) := mem_of_superset
    ((arc_open u v).mem_nhds (Set.mem_image_of_mem _ hy)) (Set.image_mono Set.Ioo_subset_Ico_self)
  exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hs _ ht).ne' (measure_ne_top _ _)

theorem occurring (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) (h m n : ℕ)
    (hn : Int.fract ((b:ℝ)^n*value b a) ∈ Set.Ico (leftEnd b h m) (leftEnd b h (m+1))) :
    0 < probability b a h m := by
  let y := (b:ℝ)^n*value b a
  have hy : Irrational y := by
    unfold y;rw [← Nat.cast_pow,irrational_natCast_mul_iff]
    exact ⟨by positivity,hi⟩
  have hs : orbit b a n ∈ (law b a).support := by
    rw [support_orbit b a hb ha];exact subset_closure (Set.mem_range_self _)
  rw [orbit_fract] at hs
  apply positive_arc _ _ _ _ _ hs
  refine ⟨lt_of_le_of_ne hn.1 ?_,hn.2⟩
  intro he
  apply hy.ne_rat ((m:ℚ)/(b:ℚ)^h+⌊y⌋)
  push_cast
  exact (Int.fract_add_floor y).symm.trans (congrArg (· + (⌊y⌋:ℝ)) he.symm)

end LambertDigits
