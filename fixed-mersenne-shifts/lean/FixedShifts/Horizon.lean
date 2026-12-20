module
public import FixedShifts.ListsOfTargets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace FixedShifts
open Filter

namespace Screen
variable {n m d j y k a D : ℕ}

theorem polynomial {e : ℕ} (he : 0 < e) (h : n ≤ ⌊(m:ℝ)^(1+1/(e:ℝ))⌋₊) :
    n^e ≤ m^(e+1) := by
  have h₁ := (show (n:ℝ) ≤ (⌊(m:ℝ)^(1+1/(e:ℝ))⌋₊:ℕ) by exact_mod_cast h).trans
    (Nat.floor_le (by positivity))
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ e
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1+1/(e:ℝ))*e=↑(e+1:ℕ) by push_cast; field_simp,Real.rpow_natCast] at h₂
  exact_mod_cast h₂

theorem ratio {c : ℕ} (hd : 0 < D) (hn : n ≤ c^D) (hm : 4*6^(2*D) ≤ m)
    (ha : m ≤ 2*n) (hr : n^(2*D) ≤ m^(2*D+1)) : 6*n ≤ m*c := by
  have hb : 6^(2*D)*m ≤ c^(2*D) := by
    have he : 4*(6^(2*D)*m) ≤ 4*(n^2) := by
      rw [← mul_assoc]
      refine (Nat.mul_le_mul_right m hm).trans ?_
      nlinarith
    have hl := Nat.le_of_mul_le_mul_left he (by decide)
    rw [show c^(2*D)=(c^D)^2 by rw [mul_comm 2 D,pow_mul]]
    exact hl.trans (Nat.pow_le_pow_left hn _)
  apply (Nat.pow_le_pow_iff_left (by positivity : 2*D ≠ 0)).mp
  rw [mul_pow,mul_pow]
  refine (Nat.mul_le_mul_left _ hr).trans ?_
  rw [pow_succ,mul_left_comm]
  exact Nat.mul_le_mul_left _ hb

theorem cofactor (F : Schedule) (hi : F.start ≤ band n) (hk : F.K (band n) = k)
    (hm : 4*6^(2*(scale k*4)) ≤ m) (ha : 2*a ≤ m) (hn : m-a < n) (hd : m-a < d)
    (hr : n^(2*(scale k*4)) ≤ m^(2*(scale k*4)+1)) (hy : y < 2*n) (hj : j ≤ depth k) :
    (y+j)/d ≤ cut k (band n) := by
  have h₁ := (max_bands (n:=n) (k:=k)).le.trans (limit_cut k (band n))
  have hl := ratio (Nat.mul_pos (scale_pos k) (by decide)) h₁ hm (by omega) hr
  have sz := (F.ok _ hi).sz
  rw [hk] at sz
  have he : depth k + 1 ≤ band n := (Nat.le_mul_of_pos_left _
    (show 0 < width k by unfold width; positivity)).trans ((narrow k).trans sz)
  have hb : band n ≤ n := (Nat.div_le_self _ _).trans (Nat.log_le_self _ _)
  have hd' : 0 < d := by omega
  have hc := Nat.mul_le_mul_right (cut k (band n)) (show m ≤ 2*d by omega)
  rw [Nat.div_le_iff_le_mul hd',mul_comm (cut k (band n))]
  rw [mul_assoc] at hc
  omega

theorem horizon (hir : Irrational (∑' a, weight ordinary a)) (a : ℕ) (q : ℚ) :
    ∃ e : ℕ, 0 < e ∧ ∀ᶠ m : ℕ in atTop,
      ∀ n ≤ ⌊(m:ℝ)^(1+1/(e:ℝ))⌋₊, ∀ A, ¬Near ordinary ((q:ℝ)/2^(m-a)) (m-a) n A := by
  obtain ⟨b,hb⟩ := threshold hir q
  let k := 2000+b
  obtain ⟨F,_,hk,_⟩ := fixed k 0 (by unfold k; omega)
  let e := 2*(scale k*4)
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.mul_pos (scale_pos _) (by decide))
  refine ⟨e,he,?_⟩
  filter_upwards [eventually_ge_atTop (a+b+2),eventually_ge_atTop (2*a),
    eventually_ge_atTop (a+2^(4*F.start)),eventually_ge_atTop (4*6^e)] with m hm ha hf ht
  intro n hn A h
  have hl := (h.limits _ h.last).1
  have hi := band_ge (n:=n) (b:=F.start) (by omega)
  have hw := polynomial he hn
  let R : Trial (q:ℝ) := ⟨F,band n,m-a,n,ordinary,A,hi,band_lo (by omega),band_hi _,
    by omega,h,fun d _ hs => by simp [shift,ordinary] at hs,
    fun d hd _ => Or.inr (by
      rw [hk]
      exact fun y hy j hj => cofactor F hi (hk _) ht ha hl (h.limits _ hd).1 hw hy hj)⟩
  exact hb R ((Nat.le_add_left b 2000).trans (hk _).ge) (show b ≤ m-a by omega)

end Screen

/-- With no changes, ordinary greedy search survives a polynomial number of steps. -/
theorem ordinary_horizon (hir : Irrational (∑' a, weight ordinary a)) (x : ℚ) (hx : 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ n ≤ ⌊(m:ℝ)^(1+δ)⌋₊,
      greedy (weight ordinary) ((x:ℝ)/2^m) n ≤ ∑' j, weight ordinary (j+n) := by
  obtain ⟨a,q,_,hq,he⟩ := Screen.normalize x hx
  obtain ⟨e,hl,h⟩ := Screen.horizon hir a q
  refine ⟨1/e,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop a,h] with m hm hh
  intro n hn
  rw [he m hm]
  exact greedy_bound (m:=m-a) (div_le_div_of_nonneg_right hq (by positivity))
    (fun j hj => hh j (hj.trans hn))

end FixedShifts
