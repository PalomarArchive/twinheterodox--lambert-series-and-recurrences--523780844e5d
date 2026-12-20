module

public import LambertVariation.DivisorBand

@[expose] public section
noncomputable section
namespace LambertVariation.Walk
open Finset Real Sieve
open scoped Classical

variable {s g d v A B r w : ℕ} {y c : ℝ} {D : Sample} {E : Finset ℕ}

def touches (s g A B d n : ℕ) :=
  ∃ v ∈ ((n+s)/g).divisors, 1 < v ∧ between A B d v

def tall (D : Sample) (y : ℝ) (w : ℕ) :=
  ∀ v ∈ w.divisors, 1 < v → exp (3*y) ≤ (v:ℝ) ∧ 3*D.W ≤ v

theorem proper_or_last (ht : tall D y ((r+s)/g)) (hr : r ∈ D.pool)
    (hs : s ≤ 2*D.R) (h : touches s g A B d r) :
    proper D s g A B d y r ∨ last s g A B d r := by
  obtain ⟨v,hv,hv',hh⟩ := h
  by_cases he : v=(r+s)/g
  · exact Or.inr (he ▸ hh : between A B d ((r+s)/g))
  have ha := Nat.mem_divisors.mp hv
  have hz := (Nat.div_mul_cancel ha.1)
  have hb : 1 < (r+s)/g/v := by
    by_contra! hl
    interval_cases (r+s)/g/v <;> simp only [zero_mul,one_mul] at hz <;> omega
  have hu := (ht _ (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd ha.1,ha.2⟩) hb).2
  have hw : D.W*v ≤ D.R := by
    have h' := (Nat.mul_le_mul_right v hu).trans (hz.le.trans (Nat.div_le_self _ _))
    rw [mul_assoc] at h'
    have := (D.mem.mp hr).1
    omega
  have hh' := Nat.le_mul_of_pos_left v D.hw
  exact Or.inl ⟨v,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hh'.trans hw⟩,
    hw,(ht v hv hv').1,hh⟩,ha.1⟩

structure Track (D : Sample) (s g : ℕ) (y : ℝ) : Prop extends Margin D y where
  size : s ≤ 2*D.R
  gcd : (D.a+s).gcd D.W = g
  big : ∀ n ∈ D.pool, tall D y ((n+s)/g)

theorem Track.contact (h : Track D s g y) (hh : Narrow A B y) :
    D.Loss (touches s g A B d) (8*exp (-2*y)) := by
  have ht := Sample.Loss.union (internal (d:=d) h.toMargin hh h.gcd)
    (terminal (d:=d) h.toMargin hh h.size h.gcd)
  exact (ht.mono (fun n hn => proper_or_last (h.big n hn) hn h.size)).weaken (by linarith)

def hits (s g A B : ℕ) (E : Finset ℕ) (n : ℕ) :=
  ∃ u ∈ g.divisors, ∃ d ∈ E, touches s g (u*A) (u*B) d n

theorem Narrow.scale (h : Narrow A B y) (hr : 0 < r) : Narrow (r*A) (r*B) y := by
  refine ⟨Nat.mul_pos hr h.pos,?_⟩
  push_cast
  convert mul_le_mul_of_nonneg_left h.ratio (Nat.cast_nonneg (α:=ℝ) r) using 1
  ring

theorem Track.affected (h : Track D s g y) (hh : Narrow A B y) :
    D.Loss (hits s g A B E) (g.divisors.card*(E.card*(8*exp (-2*y)))) := by
  apply Sample.loss_list
  intro u hu
  apply Sample.loss_list
  intro d _
  exact h.contact (hh.scale (Nat.pos_of_mem_divisors hu))

end LambertVariation.Walk
