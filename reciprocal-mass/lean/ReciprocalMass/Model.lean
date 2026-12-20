module

public import ReciprocalMass.Rules
public import ReciprocalMass.Discrepancy

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Scale
open scoped Classical

/-- Data for either one of the two choices of residues at small primes. -/
structure Model where
  t : ℝ
  J : ℕ
  D : ℕ
  Z : ℕ
  W : ℕ
  L : ℕ
  d : ℕ → ℕ
  U : Finset ℕ
  large : 1000 ≤ t
  short : (J:ℝ) ≤ t
  few : 8*(J:ℝ) ≤ exp t
  safe : 2*J ≤ D
  order : D ≤ Z
  medium_size : 3 ≤ Z
  medium_low : exp (2*t) < (Z:ℝ)+1
  medium_bill : bill J (band D Z) ≤ t/100
  divides : Complete L ⌊radius t⌋₊
  covered : (Z:ℝ) ≤ radius t
  loc : ∀ e ∈ U, Rough Z (rest W e) ∧ (e:ℝ) ≤ radius t
  budget : 4 * (∑ e ∈ U, dues d J W e) ≤ t/100

namespace Model
variable (A : Model) {F G : Finset ℕ} {Y : ℕ}

def rulesFor (F : Finset ℕ) := sieve A.d A.J A.W A.D A.Z F

def below (y : ℝ) := A.U.filter fun e : ℕ => (e:ℝ) < radius y

def event (y : ℝ) := A.rulesFor (A.below y)

def level (y : ℝ) := V A.L (A.event y)

theorem complete (hy : (Y:ℝ) ≤ radius A.t) : Complete A.L Y :=
  ⟨A.divides.1,fun _ hn h => A.divides.2 _ hn (h.trans (Nat.le_floor hy))⟩

theorem fits (h : F ⊆ A.U) :
    Fits A.J ⌊radius A.t⌋₊ (A.rulesFor F) (band A.D ⌊radius A.t⌋₊) :=
  sieve_fits A.d A.J A.order (Nat.le_floor A.covered) fun _ he =>
    ⟨(A.loc _ (h he)).1,Nat.le_floor (A.loc _ (h he)).2⟩

theorem ratio_aux (h : F ∪ G ⊆ A.U) :
    V A.L (A.rulesFor G) ≤ exp (4 * ∑ e ∈ F, dues A.d A.J A.W e) *
      V A.L (A.rulesFor (F ∪ G)) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert e F he ih =>
    rw [insert_union] at h ⊢
    obtain ⟨hr,hu⟩ := A.loc _ (h (mem_insert_self ..))
    have hf := A.fits h
    unfold rulesFor at hf ⊢
    rw [sieve_insert] at hf
    have hx := add_rules A.divides (band_safe A.safe _) hf
      (rule_price hr A.medium_size ((show (rest A.W e:ℝ) ≤ e by
        exact_mod_cast rest_le _ _).trans hu) A.medium_low A.few _)
    rw [rule_cost] at hx
    rw [sieve_insert,sum_insert he,add_comm (dues ..),mul_add,exp_add,mul_assoc]
    exact (ih ((subset_insert ..).trans h)).trans
      (mul_le_mul_of_nonneg_left hx (exp_pos _).le)

theorem cost_floor (h : F ⊆ A.U) : exp (-A.t/50) ≤ V A.L (A.rulesFor F) := by
  have hb : 1 ≤ exp (bill A.J (band A.D A.Z)) * V A.L (A.rulesFor ∅) := by
    simp only [rulesFor,sieve,biUnion_empty,empty_union]
    apply baseline (medium_fits _ _ _) (A.complete A.covered) (band_safe A.safe _)
    intro f hf
    exact (mem_band.mp (mem_product.mp hf).2).1.one_lt
  have hh := A.ratio_aux (F := F) (G := ∅) (by simpa using h)
  rw [union_empty] at hh
  have h' := hb.trans (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  rw [← mul_assoc,← exp_add] at h'
  have hc : 4 * ∑ e ∈ F, dues A.d A.J A.W e ≤ A.t/100 :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h
      (fun _ _ _ => dues_nn ..)) (by norm_num)).trans A.budget
  rw [show -A.t/50 = -(A.t/50) by ring,exp_neg,← one_div,div_le_iff₀ (exp_pos _),mul_comm]
  exact h'.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by linarith only [A.medium_bill,hc])) (V_nn ..))

theorem level_floor (y : ℝ) : exp (-A.t/50) ≤ A.level y := A.cost_floor (filter_subset ..)

theorem monotone {y z : ℝ} (hy : y ≤ z) : A.below y ⊆ A.below z := by
  intro e he
  obtain ⟨he',hl⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he',hl.trans_le (radius_mono hy)⟩

theorem event_mono {y z : ℝ} (hy : y ≤ z) : A.event y ⊆ A.event z :=
  sieve_mono _ _ _ _ _ (A.monotone hy)

theorem event_fits {y : ℝ} (hz : (A.Z:ℝ) ≤ radius y) :
    Fits A.J ⌊radius y⌋₊ (A.event y) (band A.D ⌊radius y⌋₊) := by
  apply sieve_fits _ _ A.order (Nat.le_floor hz)
  intro e he
  obtain ⟨he',hl⟩ := mem_filter.mp he
  exact ⟨(A.loc _ he').1,Nat.le_floor hl.le⟩

theorem ratio {y z r : ℝ} (hy : y ≤ z) (hr : Zone A.U (dues A.d A.J A.W) r z) :
    A.level y ≤ exp (4*r*(z-y)) * A.level z := by
  have hm := A.monotone hy
  have h := A.ratio_aux (F := A.below z \ A.below y) (G := A.below y)
    (by rw [sdiff_union_of_subset hm]; exact filter_subset ..)
  rw [sdiff_union_of_subset hm] at h
  refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (V_nn ..))
  have he : A.below z \ A.below y = A.U.filter
      (fun d : ℕ => radius y ≤ d ∧ (d:ℝ) < radius z) := by
    ext e
    simp only [below,mem_sdiff,mem_filter,not_and,not_lt]
    tauto
  rw [he,sum_filter,mul_assoc 4 r]
  exact mul_le_mul_of_nonneg_left (hr y hy) (by norm_num)

end Model
end ReciprocalMass.Sieve
