module
public import ReciprocalMass.Partition

@[expose] public section
noncomputable section
namespace ReciprocalMass.Example
open Finset Real

def count (y : ℝ) : ℝ := #(below y)

theorem quadratic {x : ℝ} (hx : 0 ≤ x) : x^2 ≤ 4 * exp x := by
  have hp : x/2 ≤ exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have hs := pow_le_pow_left₀ (by positivity) hp 2
  rw [sq (exp _),← exp_add,add_halves] at hs
  linarith

theorem slice_error {k : ℕ} (hk : 3 ≤ k) {y : ℝ} (h : exp k ≤ y) (g : y ≤ exp (k+1)) :
    |(k:ℝ)*count y - y| ≤ |(k:ℝ)*count (exp k) - exp k| + k := by
  have hk0 : 0 < k := by omega
  have hp : 0 < (k:ℝ) := by positivity
  have ht := mul_le_mul_of_nonneg_left (card_slice k y hk0 h) hp.le
  rw [show ∀ a : ℝ, (k:ℝ)*|a| = |(k:ℝ)*a| by intro a; rw [abs_mul,abs_of_pos hp],mul_one,mul_sub,mul_div_cancel₀ _ hp.ne'] at ht
  have he : count y = count (exp k) + #(slice k y) := by
    rw [count,split hk h g,card_union_of_disjoint (separate hk0 y),Nat.cast_add,count]
  rw [he, show (k:ℝ)*(count (exp k)+#(slice k y))-y =
      ((k:ℝ)*count (exp k)-exp k) + ((k:ℝ)*#(slice k y)-(y-exp k)) by ring]
  exact (abs_add_le _ _).trans (add_le_add le_rfl ht)

theorem boundary {k : ℕ} (hk : 3 ≤ k) :
    k * |(k:ℝ) * count (exp k) - exp k| ≤ 100 * exp k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [count,Nat.cast_ofNat,start,card_empty,Nat.cast_zero,mul_zero,zero_sub,abs_neg,
      abs_of_pos (exp_pos _)]
    linarith [exp_pos 3]
  | succ k hk ih =>
    have ha : 3 ≤ (k:ℝ) := by exact_mod_cast hk
    have hp : 0 < (k:ℝ) := by linarith
    set x := exp ((k:ℝ)+1)
    have he : 2 * exp k ≤ x := by
      rw [show x = exp 1 * exp k by rw [← exp_add,add_comm]]
      gcongr
      linarith [Real.add_one_le_exp 1]
    have hx : exp k ≤ x := by linarith [exp_pos k]
    have hq := quadratic (show 0 ≤ (k:ℝ) by positivity)
    have hs := mul_le_mul_of_nonneg_left (slice_error hk hx le_rfl) hp.le
    have h₁ : (k:ℝ) * |k * count x - x| ≤ 52*x := by linarith
    have h₂ : |(k:ℝ)*count x - x| ≤ 18*x := by
      linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg ((k:ℝ)*count x - x)),exp_pos k]
    have h₃ : (k:ℝ)*count x ≤ 19*x := by linarith [le_abs_self ((k:ℝ)*count x-x)]
    have hn : 0 ≤ count x := by unfold count; positivity
    have h₄ : count x ≤ 7*x := by linarith [mul_le_mul_of_nonneg_right ha hn,exp_pos k]
    have h₅ := abs_add_le ((k:ℝ)*count x-x) (count x)
    rw [abs_of_nonneg hn, show (k:ℝ)*count x-x+count x = (k+1)*count x-x by ring] at h₅
    rw [Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left h₅ (by positivity)).trans ?_
    linarith [exp_pos k]

theorem one_more {x : ℝ} (hx : 0 < x) :
    count x ≤ #(through logBlocks x) ∧ (#(through logBlocks x):ℝ) ≤ count x + 1 := by
  have hlo : below x ⊆ through logBlocks x := by
    intro d hd
    obtain ⟨h,hb⟩ := mem_below.mp hd
    exact (mem_through hx.le).mpr ⟨(composite d hb).1.le,h.le,hb⟩
  have hhi : through logBlocks x ⊆ insert ⌊x⌋₊ (below x) := by
    intro d hd
    obtain ⟨_,h,hb⟩ := (mem_through hx.le).mp hd
    rcases h.eq_or_lt with he|hl
    · rw [← he,Nat.floor_natCast]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_below.mpr ⟨hl,hb⟩)
  unfold count
  have h := (card_le_card hhi).trans (card_insert_le _ _)
  exact ⟨by exact_mod_cast card_le_card hlo,by exact_mod_cast h⟩

theorem budget {x : ℝ} {k : ℕ} (hk : 3 ≤ k) (hx : exp k ≤ x) (hu : x ≤ exp (k+1)) :
    (k:ℝ) * |(#(through logBlocks x):ℝ)*log x - x| ≤ 160*x := by
  have hp := (exp_pos _).trans_le hx
  have h₁ := (le_log_iff_exp_le hp).mpr hx
  have h₂ := (log_le_iff_le_exp hp).mpr hu
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have he := quadratic (show 0 ≤ (k:ℝ) by positivity)
  have hr : (k:ℝ) * |k * count x - x| ≤ 104*x := by
    linarith [boundary hk,mul_le_mul_of_nonneg_left (slice_error hk hx hu) (show 0 ≤ (k:ℝ) by positivity)]
  have hs : |(k:ℝ)*count x - x| ≤ 35*x := by
    linarith [mul_le_mul_of_nonneg_right hk' (abs_nonneg ((k:ℝ)*count x - x))]
  have ht : (k:ℝ) * count x ≤ 36*x := by linarith [le_abs_self ((k:ℝ)*count x-x)]
  have hn : 0 ≤ count x := by unfold count; positivity
  obtain ⟨hlo,hhi⟩ := one_more hp
  have h₃ : (k:ℝ)*count x ≤ (#(through logBlocks x):ℝ)*log x := by
    rw [mul_comm]
    gcongr
  have h₄ := mul_le_mul hhi h₂ (by linarith) (by positivity)
  have hl : |(#(through logBlocks x):ℝ)*log x-x| ≤ |(k:ℝ)*count x-x| + count x + k + 1 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self ((k:ℝ)*count x-x),neg_le_abs ((k:ℝ)*count x-x)]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  linarith [Real.add_one_le_exp k]

end ReciprocalMass.Example

namespace ReciprocalMass
open Finset Real Filter Example
open scoped Topology

theorem block_count :
    Tendsto (fun x : ℝ => (#(through logBlocks x):ℝ) / (x / log x)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (160/ε + 4)),
    eventually_ge_atTop 1] with x hl hx
  have h₀ := zero_lt_one.trans_le hx
  have hp : 0 < 160/ε := by positivity
  let k := ⌊log x⌋₊
  have hu : log x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : 3 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk' : 0 < (k:ℝ) := by linarith
  have hx' := (le_log_iff_exp_le h₀).mp (Nat.floor_le (by linarith : 0 ≤ log x))
  have h := budget hk hx' ((log_le_iff_le_exp h₀).mp hu.le)
  rw [Real.dist_eq, div_div_eq_mul_div, show ∀ a : ℝ, a / x - 1 = (a-x) / x by intro a; rw [sub_div,div_self h₀.ne'], abs_div, abs_of_pos h₀,
    div_lt_iff₀ h₀]
  apply lt_of_mul_lt_mul_left _ hk'.le
  have he : 160 < (k:ℝ)*ε := (div_lt_iff₀ hε).mp (by linarith)
  rw [← mul_assoc]
  exact h.trans_lt (mul_lt_mul_of_pos_right he h₀)

end ReciprocalMass
