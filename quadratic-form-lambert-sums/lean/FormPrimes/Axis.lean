module

public import FormPrimes.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

/-- In the degenerate case a unimodular basis turns the equation
    into a square constraint with one free coordinate. -/
def Axis (e f : ℤ) (prim : Bool) (m r s n : ℤ) :=
  ∃ x y : ℤ, f*x^2 = e*n ∧ x ≡ r [ZMOD m] ∧ y ≡ s [ZMOD m] ∧
    (prim = true → IsRelPrime x y)

private theorem coordinates (a b : ℤ) (ha : a ≠ 0) :
    ∃ g u v h k : ℤ, g ≠ 0 ∧ a = g*u ∧ b = g*v ∧ h*u+k*v=1 := by
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left a b
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right a b
  have hg : (Int.gcd a b:ℤ) ≠ 0 := by
    intro e
    rw [e,zero_mul] at hu
    exact ha hu
  refine ⟨_,u,v,Int.gcdA a b,Int.gcdB a b,hg,hu,hv,?_⟩
  apply mul_left_cancel₀ hg
  calc
    _ = (↑(Int.gcd a b)*u)*Int.gcdA a b + (↑(Int.gcd a b)*v)*Int.gcdB a b := by ring
    _ = _ := by rw [← hu,← hv,mul_one,← Int.gcd_eq_gcd_ab]

private theorem primitive_map {x y a b c d : ℤ} (h : a*d-b*c=1) (t : IsRelPrime x y) :
    IsRelPrime (a*x+b*y) (c*x+d*y) := by
  intro k hk hl
  apply t
  · have he : x = d*(a*x+b*y)-b*(c*x+d*y) := by
      calc
        _ = (a*d-b*c)*x := by rw [h,one_mul]
        _ = _ := by ring
    exact he.symm ▸ (dvd_sub (dvd_mul_of_dvd_right hk d) (dvd_mul_of_dvd_right hl b))
  · have he : y = a*(c*x+d*y)-c*(a*x+b*y) := by
      calc
        _ = (a*d-b*c)*y := by rw [h,one_mul]
        _ = _ := by ring
    exact he.symm ▸ (dvd_sub (dvd_mul_of_dvd_right hl a) (dvd_mul_of_dvd_right hk c))

private theorem to_axis (Q : Form) (prim : Bool) (m r s u v h k e f : ℤ) (he : e ≠ 0)
    (hu : h*u+k*v=1) (hv : ∀ x y : ℤ, e*value Q x y = f*(u*x+v*y)^2) (n : ℤ) :
    represents Q prim m r s n ↔ Axis e f prim m (u*r+v*s) (-k*r+h*s) n := by
  have eq1 (x y : ℤ) : h*(u*x+v*y) + (-v)*(-k*x+h*y) = x := by
    calc
      _ = (h*u+k*v)*x := by ring
      _ = x := by rw [hu,one_mul]
  have eq2 (x y : ℤ) : k*(u*x+v*y) + u*(-k*x+h*y) = y := by
    calc
      _ = (h*u+k*v)*y := by ring
      _ = y := by rw [hu,one_mul]
  constructor
  · rintro ⟨x,y,rfl,hx,hy,hp⟩
    exact ⟨_,_,(hv x y).symm,(hx.mul_left u).add (hy.mul_left v),
      (hx.mul_left (-k)).add (hy.mul_left h),fun t => primitive_map
        (by rw [show u*h-v*(-k)=h*u+k*v by ring,hu]) (hp t)⟩
  rintro ⟨x,y,hv',hx,hy,hp⟩
  refine ⟨h*x+(-v)*y,k*x+u*y,mul_left_cancel₀ he ?_,?_,?_,fun t => primitive_map ?_ (hp t)⟩
  · rw [hv,show u*(h*x+ -v*y)+v*(k*x+u*y) = (h*u+k*v)*x by ring,hu,one_mul,hv']
  · simpa only [eq1] using (hx.mul_left h).add (hy.mul_left (-v))
  · simpa only [eq2] using (hx.mul_left k).add (hy.mul_left u)
  · rw [show h*u- -v*k = h*u+k*v by ring,hu]

theorem axis_case (Q : Form) (hd : disc Q = 0) (prim : Bool) (m r s : ℤ) :
    ∃ e f r' s' : ℤ, ∀ n : ℤ, represents Q prim m r s n ↔ Axis e f prim m r' s' n := by
  unfold disc at hd
  by_cases ha : Q.a = 0
  · have hc : Q.c = 0 := by rw [ha] at hd; nlinarith [sq_nonneg Q.c]
    refine ⟨1,Q.d,0*r+1*s,-1*r+0*s,to_axis Q prim m r s 0 1 0 1 1 Q.d (by decide)
      (by decide) ?_⟩
    intro x y
    simp [value,ha,hc]
  obtain ⟨g,u,v,h,k,_,ha',hc,hu⟩ := coordinates (2*Q.a) Q.c (mul_ne_zero (by decide) ha)
  refine ⟨4*Q.a,g^2,_,_,to_axis Q prim m r s u v h k _ _ (mul_ne_zero (by decide) ha) hu ?_⟩
  intro x y
  calc
    4*Q.a * value Q x y = (2*Q.a*x+Q.c*y)^2 := by
      unfold value
      linear_combination -y^2 * hd
    _ = _ := by rw [ha',hc]; ring
end FormPrimes
