module
public import MersenneShifts.Denominators

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts
namespace Restoration

variable {a : ℕ → ℕ}

/-- If the exceptional step were permanent, a later exponent would be
a multiple of an earlier odd exponent, saving a whole Mersenne factor. -/
theorem recurrent (h : ∀ i, 3 ≤ a i) {k : ℕ}
    (he : ∀ i ≥ k, a (i+1)+1 = 2*a i) :
    ∃ j ≥ k, 1 < Nat.gcd (common a (j+1)) (A (a (j+1))) := by
  let m := a (k+1)
  have hm : 3 ≤ m := h _
  have ho : Odd m := ⟨a k-1,by dsimp [m]; have := he k le_rfl; have := h k; omega⟩
  have hr (v : ℕ) : a (k+v+1) = 2^v * (m-1) + 1 := by
    induction v with
    | zero => simp [m]; omega
    | succ v ih =>
      rw [pow_succ',mul_assoc]
      have hstep := he (k+v+1) (by omega)
      rw [show k+v.succ+1 = k+v+1+1 by omega]; omega
  have ht := Nat.totient_pos.mpr (show 0 < m by omega)
  have hd : m ∣ a (k+m.totient+1) := by
    rw [hr]
    have hm' := ((Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)).mul_right (m-1)).add_right 1
    rw [one_mul, Nat.sub_add_cancel (by omega)] at hm'
    exact (hm'.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  refine ⟨k+m.totient,by omega,?_⟩
  have hb : 8 ≤ 2^m := Nat.pow_le_pow_right (n:=2) (by decide) hm
  apply lt_of_lt_of_le (show 1 < 2^m-1 by omega)
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (apos (h _))) (Nat.dvd_gcd
    ((dvd_mul_left _ _).trans (cdvd (a:=a) (i:=k+1) (by omega)))
    ((Nat.pow_sub_one_dvd_pow_sub_one 2 hd).trans (dvd_mul_left _ _)))

theorem halve (h : ∀ i, 3 ≤ a i) (ha : StrictMono a) (sp : ∀ i, 2 * a i ≤ a (i+1) + 2)
    (k : ℕ) (hk : 6 ≤ k) : ∃ j ≥ k, 2 * weight a j ≤ weight a k := by
  have st i (hi : k ≤ i) := step h sp i ((hk.trans hi).trans (ha.id_le i))
  have mono : ∀ i ≥ k, weight a i ≤ weight a k := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (st i hi).1.trans ih
  by_contra! bad
  have ex i (hi : k ≤ i) := (st i hi).2.resolve_left
    (not_le.mpr ((mono _ hi).trans_lt (bad (i+1) (by omega))))
  obtain ⟨j,hj,hg⟩ := recurrent h (k:=k) (fun i hi => (ex i hi).1)
  exact hg.ne (ex j hj).2.symm

theorem small_weight (h : ∀ i, 3 ≤ a i) (ha : StrictMono a) (sp : ∀ i, 2 * a i ≤ a (i+1) + 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ k, weight a k < ε := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (weight a 6 / ε) (by norm_num : (1:ℝ) < 2)
  have grow : ∀ r : ℕ, ∃ k ≥ 6, 2^r * weight a k ≤ weight a 6 := by
    intro r
    induction r with
    | zero => exact ⟨6, le_rfl, by simp⟩
    | succ r ih =>
      obtain ⟨i,hi,he⟩ := ih
      obtain ⟨j,hj,hj'⟩ := halve h ha sp i hi
      refine ⟨j,hi.trans hj,?_⟩
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hj' (by positivity)).trans he
  obtain ⟨k,_,hk⟩ := grow n
  exact ⟨k,lt_of_mul_lt_mul_left (hk.trans_lt ((div_lt_iff₀ hε).mp hn)) (by positivity)⟩

end Restoration
open Restoration

/-- Proposition 12. Infinite changes with the relaxed spacing give an irrational correction. -/
theorem spaced_correction {a : ℕ → ℕ} (h : ∀ i, 3 ≤ a i)
    (sp : ∀ i, 2 * a i ≤ a (i+1) + 2) : Irrational (∑' i, correction (a i)) := by
  have ha : StrictMono a := strictMono_nat_of_lt_succ (fun i => by have := h i; have := sp i; omega)
  rintro ⟨x,hx⟩
  have hd : 0 < (x.den:ℝ) := by exact_mod_cast x.den_pos
  obtain ⟨k,hk⟩ := small_weight h ha sp (show (0:ℝ) < 1 / (1024 * x.den) by positivity)
  obtain ⟨p,hp,hu⟩ := approximate h ha x (k+1)
  have hc : 0 < (common a (k+1):ℝ) := by exact_mod_cast cpos h _
  have hq : 0 < (x.den:ℝ) * (4 * common a (k+1)) := by positivity
  rw [← hx,sub_self,sub_zero] at hp hu
  push_cast at hp hu
  have hp1 : (1:ℝ) ≤ p := by
    have hpos : 0 < p := by exact_mod_cast (div_pos_iff_of_pos_right hq).mp hp
    exact_mod_cast (show (1:ℤ) ≤ p by omega)
  rw [div_le_div_iff₀ hq (by positivity)] at hu
  rw [weight,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hk
  have hs : (4:ℝ)^(2*a k) ≤ 4^(a (k+1)+2) := pow_le_pow_right₀ (by norm_num) (sp k)
  rw [pow_add] at hs
  have hle := (le_mul_of_one_le_left (show (0:ℝ) ≤ 4^(a (k+1)) by positivity) hp1).trans hu
  linarith

end MersenneShifts
