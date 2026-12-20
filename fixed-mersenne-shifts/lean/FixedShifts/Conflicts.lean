module
public import FixedShifts.Grid
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset

variable {N q d x y U : ℕ}

theorem class_size {S : Finset ℕ} (hd : 0 < d) (hu : ∀ u ∈ S, u < N)
    (hc : ∀ u ∈ S, ∀ v ∈ S, u ≡ v [MOD d]) :
    (#S:ℝ) ≤ N / (d:ℝ) + 1 := by
  rcases S.eq_empty_or_nonempty with he | ⟨v,hv⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have h : S ⊆ CoprimeSums.Sieve.sample id (fun _ => ∅) ∅ N d v := by
    intro u ha
    exact mem_filter.mpr ⟨mem_range.mpr (hu u ha),hc u ha v hv,by simp⟩
  refine (Nat.cast_le.mpr (card_le_card h)).trans ?_
  exact (sub_le_iff_le_add'.mp (abs_le.mp
    (CoprimeSums.Sieve.empty_error id (fun _ => ∅) N d v hd)).2)

theorem same_class (x : ℕ) {u v d : ℕ} (hu : d ∣ u+x) (hv : d ∣ v+x) : u ≡ v [MOD d] :=
  Nat.ModEq.add_right_cancel' x
    ((Nat.modEq_zero_iff_dvd.mpr hu).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm)

def clashes (N d x y : ℕ) :=
  (range N).filter fun u => d+1 ∣ u+x ∧ d ∣ u+y

theorem clashes_size (N x y : ℕ) (hd : 0 < d) :
    (#(clashes N d x y):ℝ) ≤ (N:ℝ)/d - (N:ℝ)/(d+1) + 1 := by
  have hc : d.Coprime (d+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  refine le_trans (class_size (show 0 < d*(d+1) by positivity)
    (fun _ hu => mem_range.mp (mem_filter.mp hu).1) ?_) ?_
  · intro u hu v hv
    obtain ⟨hx,hy⟩ := (mem_filter.mp hu).2
    obtain ⟨hx',hy'⟩ := (mem_filter.mp hv).2
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨same_class y hy hy',same_class x hx hx'⟩
  push_cast
  exact le_of_eq (by field_simp; ring)

def internal (N q x y : ℕ) :=
  (Ico q (2*N/q)).biUnion (fun d => clashes N d x y)

theorem internal_mem (hU : U < N) (hx : x ≤ N) (hq : 0 < q) (hqd : q < d)
    (hd : d ∣ U+x) (ha : q < (U+x)/d) (he : d-1 ∣ U+y) :
    U ∈ internal N q x y := by
  have he' : d-1+1=d := by omega
  have h : d*q ≤ 2*N := by
    calc
      _ ≤ d*((U+x)/d) := Nat.mul_le_mul_left _ ha.le
      _ ≤ U+x := Nat.mul_div_le _ _
      _ ≤ _ := by omega
  have l := (Nat.le_div_iff_mul_le hq).mpr h
  exact mem_biUnion.mpr ⟨d-1,mem_Ico.mpr ⟨by omega,by omega⟩,
    mem_filter.mpr ⟨mem_range.mpr hU,he'.symm ▸ hd,he⟩⟩

theorem internal_size (N x y : ℕ) (hq : 0 < q) : #(internal N q x y)*q ≤ 3*N := by
  let K := 2*N/q
  by_cases hk : q ≤ K
  case neg =>
    have he : Ico q (2*N/q) = ∅ := Ico_eq_empty_of_le (le_of_not_ge hk)
    simp [internal,he]
  let f := fun d : ℕ => (N:ℝ)/d
  have aux : (#(internal N q x y):ℝ) ≤ (N:ℝ)/q + K := by
    calc
      _ ≤ ↑(∑ d ∈ Ico q K, #(clashes N d x y)) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ d ∈ Ico q K, (f d-f (d+1)+1) := by
        rw [Nat.cast_sum]
        refine sum_le_sum fun d hd => ?_
        simpa [f] using clashes_size N x y (hq.trans_le (mem_Ico.mp hd).1)
      _ = f q - f K + #(Ico q K) := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
        simp_rw [← neg_sub (f (_+1)) (f _)]
        rw [sum_neg_distrib, sum_Ico_eq_sub _ hk, sum_range_sub,sum_range_sub]
        ring
      _ ≤ _ := by
        have h1 : (#(Ico q K):ℝ) ≤ K := Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)
        exact add_le_add (sub_le_self _ (by unfold f; positivity)) h1
  have hK : (K:ℝ)*q ≤ 2*N := by exact_mod_cast Nat.div_mul_le_self (2*N) q
  have h := mul_le_mul_of_nonneg_right aux (Nat.cast_nonneg q)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at h
  have : (#(internal N q x y):ℝ)*q ≤ 3*N := by linarith
  exact_mod_cast this

end FixedShifts.Screen
