module

public import ReciprocalMass.Separate
public import Mathlib.Data.Nat.Factorization.PrimePow

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical Topology

def part (p d : ℕ) := p^d.factorization p

def replace (p d u : ℕ) := d / part p d * part p u

variable {a : ℕ → ℤ} {p n u : ℕ}

theorem part_pos (p d : ℕ) : 0 < part p d := Nat.ordProj_pos d p
theorem part_dvd (p d : ℕ) : part p d ∣ d := Nat.ordProj_dvd d p

theorem part_le {p d : ℕ} (hd : 0 < d) : part p d ≤ d :=
  Nat.le_of_dvd hd (part_dvd p d)

theorem replace_self (p d : ℕ) : replace p d d = d :=
  Nat.div_mul_cancel (part_dvd p d)

theorem replace_pos (p u : ℕ) (hn : 0 < n) : 0 < replace p n u :=
  Nat.mul_pos (Nat.div_pos (part_le hn) (part_pos ..)) (part_pos ..)

theorem part_congr {k : ℕ} (hp : p.Prime) (hn : 0 < n) (hu : 0 < u)
    (h : n ≡ u [MOD p^k]) (ha : ¬ p^(k+1) ∣ n) (hb : ¬ p^(k+1) ∣ u) :
    part p n = part p u := by
  have le (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (he : x ≡ y [MOD p^k])
      (hnx : ¬ p^(k+1) ∣ x) : x.factorization p ≤ y.factorization p := by
    rw [hp.pow_dvd_iff_le_factorization hx.ne'] at hnx
    exact (hp.pow_dvd_iff_le_factorization hy.ne').mp
      ((he.dvd_iff (pow_dvd_pow p (by omega : x.factorization p ≤ k))).mp (part_dvd ..))
  unfold part
  rw [le_antisymm (le _ _ hn hu h ha) (le _ _ hu hn h.symm hb)]

theorem part_of_two {k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (h : p^k ∣ n) (h' : ¬ p^(k+1) ∣ n) : part p n = p^k := by
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at h h'
  rw [part,show n.factorization p = k by omega]

theorem factor_replace {q : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (replace p n u).factorization q = if q = p then u.factorization q else n.factorization q := by
  rw [replace, Nat.factorization_mul (Nat.div_pos (part_le hn) (part_pos ..)).ne'
    (part_pos ..).ne',Finsupp.add_apply,part,part,Nat.factorization_ordCompl]
  by_cases he : q = p
  · subst q; simp [hp.factorization_self]
  simp [he,hp.factorization]

namespace Record
variable (r : Record a)

def k := r.t.factorization r.p - 1
def B := r.p ^ r.k
def A := r.B * (r.p/2)
def lift (i : ℕ) := r.A + r.P*i

theorem B_pos : 0 < r.B := pow_pos r.prime.pos _

theorem P_eq : r.P = r.p^(r.k+1) := by
  have hf := r.prime.factorization_pos_of_dvd r.pos.ne' r.divides
  rw [P,k,Nat.sub_add_cancel hf]

theorem P_mul : r.P = r.B * r.p := by rw [r.P_eq,pow_succ,B]

theorem P_pos : 0 < r.P := part_pos _ _

theorem P_dvd : r.P ∣ r.t := part_dvd _ _

theorem P_le : r.P ≤ r.t := Nat.le_of_dvd r.pos r.P_dvd

theorem midpoint : r.P ≤ 3*r.A ∧ 2*r.A ≤ r.P := by
  have hp := r.prime.two_le
  rw [A,P_mul,mul_left_comm 3,mul_left_comm 2]
  exact ⟨Nat.mul_le_mul_left _ (by omega), Nat.mul_le_mul_left _ (by omega)⟩

theorem A_pos : 0 < r.A := by have := r.midpoint; have := r.P_pos; omega

theorem lift_pos (i : ℕ) : 0 < r.lift i := r.A_pos.trans_le (Nat.le_add_right ..)

theorem lift_mod (i : ℕ) : r.lift i ≡ r.A [MOD r.P] := by
  simp [lift,Nat.ModEq]

theorem lift_B (i : ℕ) : r.B ∣ r.lift i := by
  exact ((r.lift_mod i).dvd_iff (by rw [r.P_mul]; exact dvd_mul_right ..)).mpr (dvd_mul_right ..)

theorem lift_part (i : ℕ) : part r.p (r.lift i) = r.B := by
  apply part_of_two r.prime (r.lift_pos i) (r.lift_B i)
  rw [← r.P_eq,(r.lift_mod i).dvd_iff (dvd_refl _)]
  intro h
  have := Nat.le_of_dvd r.A_pos h
  have := r.midpoint
  have := r.A_pos
  omega

theorem center_lift (i : ℕ) : replace r.p r.t (r.lift i) = r.t/r.p := by
  rw [replace,r.lift_part]
  apply Nat.eq_of_mul_eq_mul_right r.prime.pos
  rw [mul_assoc,← r.P_mul, Nat.div_mul_cancel r.divides]
  exact Nat.div_mul_cancel r.P_dvd

end Record
end ReciprocalMass
