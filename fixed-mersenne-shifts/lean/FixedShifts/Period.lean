module
public import FixedShifts.ReadingLimit
public import Mathlib.Data.Nat.ModEq

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset Filter Topology Words

theorem power_repeat (d : ℕ) (hd : 0 < d) : ∃ a p : ℕ, 0 < p ∧
    ∀ i j, a ≤ i → a ≤ j → i ≡ j [MOD p] → 2^i ≡ 2^j [MOD d] := by
  let g := fun n : ℕ => (⟨2^n % d, Nat.mod_lt _ hd⟩ : Fin d)
  have dup : ∃ a b, a < b ∧ 2^a ≡ 2^b [MOD d] := by
    obtain ⟨a,b,h,he⟩ := Finite.exists_ne_map_eq_of_infinite g
    have h' : 2^a ≡ 2^b [MOD d] := congrArg Fin.val he
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨_,_,h,h'⟩
    · exact ⟨_,_,h,h'.symm⟩
  obtain ⟨a,b,h,he⟩ := dup
  let p := b-a
  have shift (n : ℕ) : 2^(a+n) ≡ 2^(a+(n+p)) [MOD d] := by
    rw [show a+(n+p)=b+n by unfold p; omega,pow_add,pow_add]
    exact he.mul_right _
  have step (n k : ℕ) : 2^(a+n) ≡ 2^(a+(n+p*k)) [MOD d] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc n]
      exact ih.trans (shift _)
  have canon (n : ℕ) : 2^(a+n%p) ≡ 2^(a+n) [MOD d] := by
    simpa only [Nat.mod_add_div] using step (n%p) (n/p)
  refine ⟨a,p,by unfold p; omega,fun i j hi hj hm => ?_⟩
  have hc : (i-a)%p=(j-a)%p := Nat.ModEq.sub_right hi hj hm
  have h₁ := canon (i-a)
  have h₂ := canon (j-a)
  rw [hc,Nat.add_sub_of_le hi] at h₁
  rw [Nat.add_sub_of_le hj] at h₂
  exact h₁.symm.trans h₂

theorem integer_limit {α : Type} {f : Filter α} [f.NeBot] {u : α → ℝ} {c : ℝ}
    (ht : Tendsto u f (𝓝 c)) (hi : ∀ᶠ a in f, ∃ k : ℤ, u a = k) :
    (∃ k : ℤ, c = k) ∧ ∀ᶠ a in f, u a = c := by
  have he := (Metric.tendsto_nhds.mp ht (1/2) (by norm_num)).and hi
  obtain ⟨r,hr,k,hk⟩ := he.exists
  rw [hk,Real.dist_eq,abs_lt] at hr
  have h : ∀ᶠ a in f, u a = k := by
    filter_upwards [he] with a ha
    obtain ⟨hl,j,hj⟩ := ha
    rw [hj,Real.dist_eq,abs_lt] at hl
    have h₁ : j < k+1 := by exact_mod_cast (show (j:ℝ) < k+1 by linarith)
    have h₂ : k < j+1 := by exact_mod_cast (show (k:ℝ) < j+1 by linarith)
    rw [hj,show j=k by omega]
  have hc := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (EventuallyEq.symm h))
  exact ⟨⟨k,hc⟩,hc.symm ▸ h⟩

variable {q : ℚ} (R : Trial (q:ℝ)) {y z : ℕ}

theorem net_formula (hy : R.Test y) (hm : R.m ≤ y) :
    ∃ r : ℕ, R.net y = 2^(y-R.m)*(q:ℝ) - (#R.shared:ℝ)/2 - r := by
  obtain ⟨r,hr⟩ := (R.readout hy).2
  refine ⟨r,?_⟩
  rw [hr,show (2:ℝ)^y=2^(y-R.m)*2^R.m by rw [← pow_add,Nat.sub_add_cancel hm]]
  field_simp

theorem multiple (hy : R.Test y) (hm : R.m ≤ y) :
    ∃ k : ℤ, R.net y * (2*q.den:ℝ) = k := by
  obtain ⟨r,hr⟩ := net_formula R hy hm
  refine ⟨2^(y-R.m)*q.num*2 - (#R.shared:ℤ)*q.den - r*(2*q.den),?_⟩
  have hd := q.den_pos
  rw [hr]
  generalize R.m = m, #R.shared = c
  rw [Rat.cast_def]
  push_cast
  field_simp

theorem same (hy : R.Test y) (hz : R.Test z) (hm : R.m ≤ y) (hm' : R.m ≤ z)
    (h : 2^(y-R.m) ≡ 2^(z-R.m) [MOD q.den]) : ∃ k : ℤ, R.net z - R.net y = k := by
  obtain ⟨r,hr⟩ := net_formula R hy hm
  obtain ⟨s,hs⟩ := net_formula R hz hm'
  obtain ⟨b,hb⟩ := h.dvd
  have ht : (2:ℝ)^(z-R.m)-2^(y-R.m) = q.den*(b:ℝ) := by exact_mod_cast hb
  have hd := q.den_pos
  refine ⟨b*q.num+r-s,?_⟩
  rw [hr,hs]
  generalize R.m = m, #R.shared = c at ht ⊢
  rw [Rat.cast_def]
  push_cast
  field_simp
  linear_combination 2*(q.num:ℝ)*ht

end FixedShifts.Screen
