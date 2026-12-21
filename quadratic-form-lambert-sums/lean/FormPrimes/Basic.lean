module

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring

@[expose] public section
namespace FormPrimes

structure Form where
  a : ℤ
  c : ℤ
  d : ℤ

def disc (Q : Form) := Q.c^2 - 4 * Q.a * Q.d

def value (Q : Form) (x y : ℤ) := Q.a * x^2 + Q.c * x * y + Q.d * y^2

/-- Modulus one removes the residue restriction. Primitivity means that every
common divisor of the two coordinates is a unit in the integers. -/
def represents (Q : Form) (prim : Bool) (m r s n : ℤ) : Prop :=
  ∃ x y : ℤ, value Q x y = n ∧ x ≡ r [ZMOD m] ∧ y ≡ s [ZMOD m] ∧
    (prim = true → IsRelPrime x y)

-- Proofs

variable (Q : Form)

private def X (u v x y : ℤ) := u*x - v*(Q.c*x + 2*Q.d*y)
private def Y (u v x y : ℤ) := u*y + v*(2*Q.a*x + Q.c*y)

variable {Q} {u v x y p m : ℤ}

private theorem norm (h : p = u^2 - disc Q * v^2) (x y : ℤ) :
    value Q (X Q u v x y) (Y Q u v x y) = p * value Q x y := by
  rw [h]; unfold X Y disc value; ring

private theorem adj (h : p = u^2 - disc Q * v^2) (x y : ℤ) :
    X Q u (-v) (X Q u v x y) (Y Q u v x y) = p*x ∧
    Y Q u (-v) (X Q u v x y) (Y Q u v x y) = p*y := by
  rw [h]; unfold X Y disc; constructor <;> ring

private theorem carries (Q : Form) {k : ℤ} (u v : ℤ) (hx : k ∣ x) (hy : k ∣ y) :
    k ∣ X Q u v x y ∧ k ∣ Y Q u v x y :=
  ⟨dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right (dvd_add
      (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)) _),
   dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right (dvd_add
      (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)) _)⟩

private theorem residue (Q : Form) (hu : u ≡ 1 [ZMOD m]) (hv : v ≡ 0 [ZMOD m])
    (x y : ℤ) : X Q u v x y ≡ x [ZMOD m] ∧ Y Q u v x y ≡ y [ZMOD m] := by
  constructor
  · simpa [X] using (hu.mul (Int.ModEq.refl x)).sub
      (hv.mul (Int.ModEq.refl (Q.c*x + 2*Q.d*y)))
  · simpa [Y] using (hu.mul (Int.ModEq.refl y)).add
      (hv.mul (Int.ModEq.refl (2*Q.a*x + Q.c*y)))

private theorem coprimeFactor (hp : Prime p) (hd : ¬p ∣ 2 * disc Q)
    (h : p = u^2 - disc Q * v^2) : ¬p ∣ 2*u := by
  intro hu
  rcases hp.dvd_mul.mp hu with h2 | hpu
  · exact hd (dvd_mul_of_dvd_left h2 _)
  have hv : p ∣ v := by
    have hh : p ∣ disc Q * v^2 := by
      rw [show disc Q * v^2 = u^2 - p by rw [h]; ring]
      exact dvd_sub (dvd_pow hpu (by decide)) (dvd_refl _)
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hh).resolve_left
      (fun e => hd (dvd_mul_of_dvd_right e _)))
  obtain ⟨i,hi⟩ := hpu
  obtain ⟨j,hj⟩ := hv
  apply hp.not_dvd_one
  refine ⟨i^2 - disc Q * j^2, mul_left_cancel₀ hp.ne_zero ?_⟩
  calc
    p * 1 = u^2 - disc Q * v^2 := by rw [mul_one]; exact h
    _ = _ := by rw [hi,hj]; ring

private theorem goodSign (hp : Prime p) (hd : ¬p ∣ 2 * disc Q)
    (h : p = u^2 - disc Q * v^2) (hxy : IsRelPrime x y) :
    ∃ t, (t = v ∨ t = -v) ∧ ¬(p ∣ X Q u t x y ∧ p ∣ Y Q u t x y) := by
  by_cases e : p ∣ X Q u v x y ∧ p ∣ Y Q u v x y
  · refine ⟨-v, Or.inr rfl, fun f => ?_⟩
    have ex := dvd_add e.1 f.1
    have ey := dvd_add e.2 f.2
    rw [show X Q u v x y + X Q u (-v) x y = 2*u*x by unfold X; ring] at ex
    rw [show Y Q u v x y + Y Q u (-v) x y = 2*u*y by unfold Y; ring] at ey
    have hn := coprimeFactor hp hd h
    exact hp.not_isUnit (hxy ((hp.dvd_mul.mp ex).resolve_left hn)
      ((hp.dvd_mul.mp ey).resolve_left hn))
  exact ⟨v, Or.inl rfl, e⟩

private theorem preserve (hp : Prime p) (h : p = u^2 - disc Q * v^2)
    (hxy : IsRelPrime x y) (hg : ¬(p ∣ X Q u v x y ∧ p ∣ Y Q u v x y)) :
    IsRelPrime (X Q u v x y) (Y Q u v x y) := by
  intro k hx hy
  obtain ⟨ex,ey⟩ := carries Q u (-v) hx hy
  rw [(adj h x y).1] at ex
  rw [(adj h x y).2] at ey
  have hk : IsRelPrime k p := by
    intro l hl hpl
    rcases hp.irreducible.dvd_iff.mp hpl with he | he
    · exact he
    · exact (hg ⟨he.dvd.trans (hl.trans hx), he.dvd.trans (hl.trans hy)⟩).elim
  exact hxy (hk.dvd_of_dvd_mul_left ex) (hk.dvd_of_dvd_mul_left ey)

/- All four products of opposite coordinates vanish modulo p. Thus one
entire image vanishes, including when the original pair vanishes. -/
private theorem divideSign (hp : Prime p) (h : p = u^2 - disc Q * v^2)
    (hw : p ∣ value Q x y) :
    ∃ t, (t = v ∨ t = -v) ∧ p ∣ X Q u t x y ∧ p ∣ Y Q u t x y := by
  have aux (i j : ℤ) : p ∣ p*i + j*value Q x y :=
    dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hw _)
  have xx : p ∣ X Q u v x y * X Q u (-v) x y := by
    convert aux (x^2) (-4*Q.d*v^2) using 1
    rw [h]; unfold X disc value; ring
  have xy : p ∣ X Q u v x y * Y Q u (-v) x y := by
    convert aux (x*y) (2*Q.c*v^2 - 2*u*v) using 1
    rw [h]; unfold X Y disc value; ring
  have yx : p ∣ Y Q u v x y * X Q u (-v) x y := by
    convert aux (x*y) (2*Q.c*v^2 + 2*u*v) using 1
    rw [h]; unfold X Y disc value; ring
  have yy : p ∣ Y Q u v x y * Y Q u (-v) x y := by
    convert aux (y^2) (-4*Q.a*v^2) using 1
    rw [h]; unfold Y disc value; ring
  by_cases e : p ∣ X Q u v x y
  · by_cases f : p ∣ Y Q u v x y
    · exact ⟨v, Or.inl rfl, e, f⟩
    exact ⟨-v, Or.inr rfl, (hp.dvd_mul.mp yx).resolve_left f, (hp.dvd_mul.mp yy).resolve_left f⟩
  exact ⟨-v, Or.inr rfl, (hp.dvd_mul.mp xx).resolve_left e, (hp.dvd_mul.mp xy).resolve_left e⟩

-- Target
theorem prime_invariance (Q : Form) (p u v m r s n : ℤ) (prim : Bool)
    (hp : Prime p) (hd : ¬p ∣ 2 * disc Q) (h : p = u^2 - disc Q * v^2)
    (hu : u ≡ 1 [ZMOD m]) (hv : v ≡ 0 [ZMOD m]) :
    represents Q prim m r s n ↔ represents Q prim m r s (p*n) := by
  have sign (t : ℤ) (ht : t = v ∨ t = -v) :
      p = u^2 - disc Q * t^2 ∧ t ≡ 0 [ZMOD m] := by
    rcases ht with rfl | rfl
    · exact ⟨h,hv⟩
    · exact ⟨by simpa using h, by simpa using hv.neg⟩
  constructor
  · rintro ⟨x,y,he,hx,hy,hq⟩
    have choice : ∃ t, (t = v ∨ t = -v) ∧
        (prim = true → ¬(p ∣ X Q u t x y ∧ p ∣ Y Q u t x y)) := by
      by_cases hpr : prim = true
      · obtain ⟨t,ht,e⟩ := goodSign hp hd h (hq hpr)
        exact ⟨t,ht,fun _ => e⟩
      exact ⟨v,Or.inl rfl,fun e => (hpr e).elim⟩
    obtain ⟨t,ht,e⟩ := choice
    obtain ⟨hh,hm⟩ := sign t ht
    obtain ⟨a,b⟩ := residue Q hu hm x y
    exact ⟨_,_,(norm hh x y).trans (congrArg (p * ·) he),a.trans hx,b.trans hy,
      fun hpr => preserve hp hh (hq hpr) (e hpr)⟩
  · rintro ⟨x,y,he,hx,hy,hq⟩
    obtain ⟨t,ht,⟨i,hi⟩,⟨j,hj⟩⟩ := divideSign hp h (show p ∣ value Q x y from ⟨n, he⟩)
    obtain ⟨hh,hm⟩ := sign t ht
    obtain ⟨a,b⟩ := adj hh x y
    rw [hi,hj,show X Q u (-t) (p*i) (p*j) = p*X Q u (-t) i j by unfold X; ring] at a
    rw [hi,hj,show Y Q u (-t) (p*i) (p*j) = p*Y Q u (-t) i j by unfold Y; ring] at b
    have ai := mul_left_cancel₀ hp.ne_zero a
    have bj := mul_left_cancel₀ hp.ne_zero b
    have rev : p = u^2 - disc Q * (-t)^2 := by simpa using hh
    have nv := norm rev i j
    rw [ai,bj,he] at nv
    obtain ⟨ri,rj⟩ := residue Q hu (show -t ≡ 0 [ZMOD m] by simpa using hm.neg) i j
    rw [ai] at ri
    rw [bj] at rj
    refine ⟨i,j,mul_left_cancel₀ hp.ne_zero nv.symm,ri.symm.trans hx,rj.symm.trans hy,?_⟩
    intro hpr k hki hkj
    obtain ⟨dx,dy⟩ := carries Q u (-t) hki hkj
    rw [ai] at dx
    rw [bj] at dy
    exact hq hpr dx dy

end FormPrimes
