module

public import PowerClasses.LongSize

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Data
open Real Filter
variable {a : ℕ → ℤ} {b r : ℕ} {d : Data a b r} {Z x C : ℝ}

theorem long_errors (v : (extended Z x).Range d x) (hx : 32 ≤ x)
    (hc : d.C ≤ x) (he : exp 512 ≤ x) :
    let s := (extended Z x).run d
    s.SmallErrors x x d.C ∧ s.Saves ⌊x⌋₊ := by
  intro s
  have h1 : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  have hg : (extended Z x).y = x := rfl
  have hb : Upper x s.B (128*s.n) := (price_bound d.n_large hx v.unit).2
  have hz : 2 ≤ Z := v.z
  have hq := hb.mul ((Upper.unit hp.le).pow 5)
  have ha : (s.a:ℝ) ≤ Z := by
    change (↑(⌈s.B*x^5⌉₊^2:ℕ):ℝ) ≤ Z
    rw [Nat.cast_pow]
    refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.ceil_lt_add_one hq.nn).le _) ?_
    exact (((hq.succ v.scale.two).pow 2).le h1 (j:=10000000*s.n)
      (by have : 2 ≤ s.n := d.n_large;omega)).trans_eq v.scale.value
  have hn : s.a ≤ s.N := Nat.cast_le (α:=ℝ) |>.mp (ha.trans (Nat.le_ceil _))
  have hj : 0 < s.J := v.design.pos
  have hd : s.a ≤ s.depth := hn.trans ((Nat.le_mul_of_pos_right _ (by positivity :
    0 < 4*s.J)).trans (Nat.le_self_pow (by decide) _))
  have hw : s.SmallErrors x x d.C :=
    ⟨by linarith,le_rfl,Nat.floor_le hp.le,rfl,rfl,Or.inl hd,
      v.total (show 16 ≤ x by linarith) (v.small (by decide))
        (by change exp (512*√(1:ℝ)) ≤ x;simpa only [sqrt_one,mul_one] using he),
      hc,v.budget,hb⟩
  exact ⟨hw,Settings.save_all v.design.hz (one_le_two.trans (hw.range v.scale).1) ha⟩

theorem extended_bound (d : Data a b r) (H : LargeSieve C) (hc : 1 ≤ C) :
    let c := searchRate (r*b)
    ∀ᶠ Z : ℝ in atTop,
      ((few a r Z (Z^(Z^(5*c))) (Z^c)).card:ℝ) < Z^(1-c) := by
  intro c
  have hn : 0 < r*b := by have := d.n_large;omega
  filter_upwards [d.extended_start,d.abundance,(yard_big hn).eventually (eventually_ge_atTop C),
    (yard_big hn).eventually (eventually_ge_atTop 32),
    (yard_big hn).eventually (eventually_ge_atTop d.C),
    (yard_big hn).eventually (eventually_ge_atTop (exp 512))] with Z v ha hC hx hd he
  let x := yard Z (r*b)
  have hz : 1 < Z := v.design.hz
  have hp := zero_lt_one.trans hz
  have hx' : 0 < x := by have : 32 ≤ x := hx;linarith
  have heq : Z^c = x := (pace_rpow c hp).symm.trans (pace_yard Z (r*b))
  obtain ⟨h1,h2⟩ := long_errors v hx hd he
  have hb : ((extended Z x).run d).Bottom := Or.inr le_rfl
  have hY : Z^((extended Z x).run d).K ≤ Z^(Z^(5*c)) := by
    rw [show 5*c = c*(5:ℕ) by push_cast;ring,Real.rpow_mul_natCast hp.le,heq,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hz.le v.power.bound
  rw [heq,Real.rpow_sub hp,Real.rpow_one,heq]
  apply lt_of_lt_of_le (v.count hc hC hb h1 h2 H ha hY)
  change 4*(Z/(8*x)) ≤ Z/x
  field_simp
  linarith
end Modular.Data
end PowerClasses
