module

public import LambertVariation.Capacity

@[expose] public section
noncomputable section
namespace LambertVariation

open Finset Real Filter Sieve
open scoped Classical

structure Ladder where
  z : ℕ → ℝ
  large : ∀ i : ℕ, 1+(i:ℝ)^2 ≤ z i

namespace Ladder
variable (L : Ladder)

def y (i : ℕ) := i*L.z i
def low (i : ℕ) := i*L.y i
def total (i : ℕ) := i*L.low i

theorem pos (i) : 1 ≤ L.z i := (le_add_of_nonneg_right (sq_nonneg _)).trans (L.large i)
theorem yn (i) : 0 ≤ L.y i := mul_nonneg (by positivity) (by linarith [L.pos i])
theorem ln (i) : 0 ≤ L.low i := mul_nonneg (by positivity) (L.yn i)
theorem tn (i) : 0 ≤ L.total i := mul_nonneg (by positivity) (L.ln i)

theorem next {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (A : ℝ) :
    ∀ᶠ i : ℕ in atTop, A*f i ≤ i*f i := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)] with i hi
  exact mul_le_mul_of_nonneg_right hi (hf i)

theorem zy (A : ℝ) : ∀ᶠ i in atTop, A*L.z i ≤ L.y i := next (fun n => by linarith [L.pos n]) A
theorem yl (A : ℝ) : ∀ᶠ i in atTop, A*L.y i ≤ L.low i := next L.yn A
theorem lt (A : ℝ) : ∀ᶠ i in atTop, A*L.low i ≤ L.total i := next L.ln A

theorem grows : Tendsto L.y atTop atTop := by
  refine tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
  exact fun i => le_mul_of_one_le_right (by positivity) (L.pos i)

theorem higher : Tendsto L.low atTop atTop := by
  rw [tendsto_atTop]
  intro a
  filter_upwards [L.grows.eventually (eventually_ge_atTop a),L.yl 1] with i hi hl
  linarith

theorem root : ∀ᶠ i in atTop, 256*√(L.total i) ≤ L.y i := by
  filter_upwards [eventually_ge_atTop 65536] with i hi
  have hh : (65536:ℝ) ≤ i := by exact_mod_cast hi
  have he : 65536*(i:ℝ) ≤ L.z i := by nlinarith [L.large i]
  apply le_of_sq_le_sq _ (L.yn i)
  rw [mul_pow,sq_sqrt (L.tn i)]
  unfold total low y
  have h := mul_le_mul_of_nonneg_right he (show 0 ≤ (i:ℝ)^2 * L.z i from
    mul_nonneg (sq_nonneg _) (by linarith [L.pos i]))
  linarith

def regime : Regime where
  U := Ultrafilter.of (atTop : Filter ℕ)
  low := L.low
  room i k x := k*x ≤ L.total i
  down := by
    intro i j k x hj hx
    rcases le_total x 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (L.tn i)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) h).trans hx
  add := by intro i k x y hx hy;push_cast at hx hy;linarith
  scale := by
    intro k M hm d
    apply Eventually.filter_mono (Ultrafilter.of_le atTop)
    filter_upwards [L.higher.eventually (eventually_ge_atTop d),
      L.lt ((k:ℝ)*100000*M^2)] with i hi hk
    have hM : 1 ≤ (M:ℝ) := by exact_mod_cast hm
    have hM' := one_le_pow₀ (n:=2) hM
    refine ⟨L.low i*M^2,hi.trans (le_mul_of_one_le_right (L.ln i) hM'),
      (le_div_iff₀ (by positivity)).mpr le_rfl,?_⟩
    intro x hx
    exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)).trans (by linarith)

theorem later {P : ℕ → Prop} (h : ∀ᶠ i in atTop, P i) : ∀ᶠ i in L.regime.along, P i :=
  h.filter_mono (Ultrafilter.of_le atTop)

end Ladder
end LambertVariation
