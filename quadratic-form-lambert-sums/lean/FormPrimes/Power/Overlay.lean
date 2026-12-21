module

public import FormPrimes.Power.Approximation

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular
open PowerClasses.Modular.Frame Real

variable {A : Rules} {S T : Finset ℕ} {R V ε δ : ℝ}
    {F : Template A S} {G : Template A T}

def Works (A : Rules) (S : Finset ℕ) (R ε : ℝ) :=
  ∃ F : Template A S, Nonempty (Bounds F R ε)

theorem allow_mul (A : Rules) (S T : Finset ℕ) (n : ℕ) :
    allow A (S ∪ T) n = allow A S n * allow A T n := by
  simp only [allow,Sieve.mark_pair,mem_union]
  congr 1
  exact propext ⟨fun h => ⟨fun p hp => h p (.inl hp),fun p hp => h p (.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

def overlay (F : Template A S) (G : Template A T) (h : Disjoint S T)
    (d : (packet S).Coprime (packet T)) (hs : Fit A S) : Template A (S ∪ T) where
  L := F.L.pair G.L h d
  w := cross F.w G.w
  mean := by
    change F.w F.L.main*G.w G.L.main = _
    rw [F.mean,G.mean,← Complex.ofReal_mul,show vol A (S ∪ T) = vol A S * vol A T from prod_union h]
  small := by
    rintro ⟨i,j⟩
    change ‖F.w i * G.w j‖ ≤ _
    rw [norm_mul,vol,prod_union h]
    exact mul_le_mul (F.small i) (G.small j) (norm_nonneg _) hs.vol_pos.le

theorem rel_mul {x y u v : ℂ} {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b)
    (he : 0 ≤ ε) (hd : δ ≤ 1)
    (hx : ‖x-u‖ ≤ ε*a) (hy : ‖y-v‖ ≤ δ*b) :
    ‖x*y-u*v‖ ≤ (2*ε+δ)*(a*b) := by
  have ha := (norm_nonneg _).trans hu
  have hb := (norm_nonneg _).trans hv
  have h : ‖y‖ ≤ 2*b := by
    linarith [norm_sub_norm_le y v,mul_le_mul_of_nonneg_right hd hb]
  rw [show x*y-u*v=(x-u)*y+u*(y-v) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul hx h (norm_nonneg _) (by positivity))
    (mul_le_mul hu hy (norm_nonneg _) ha)).trans_eq ?_
  ring

theorem Bounds.combine (H : Bounds F R (ε*vol A S)) (J : Bounds G V (δ*vol A T))
    (h : Disjoint S T) (hs : Fit A S) (ht : Fit A T) (hr : 0 ≤ R) (hv : 0 ≤ V)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hδ : δ ≤ 1) :
    Works A (S ∪ T) (3*(R*V)) ((6*ε+3*δ)*vol A (S ∪ T)) := by
  have d := sep hs.primes ht.primes h
  have hw : vol A (S ∪ T) = vol A S * vol A T := prod_union h
  have hu := H.upper.mul J.upper h d
  have hl := H.lower.mul J.upper h d
  have hq := H.upper.mul J.lower h d
  have hb := hs.vol_pos
  have hc := ht.vol_pos
  have hm {x : F.L.I → ℂ} {y : G.L.I → ℂ}
      (hx : ∀ i, ‖x i-F.w i‖ ≤ ε*vol A S) (hy : ∀ i, ‖y i-G.w i‖ ≤ δ*vol A T)
      (i : F.L.I × G.L.I) :
      ‖cross x y i-cross F.w G.w i‖ ≤ (2*ε+δ)*vol A (S ∪ T) := by
    rw [hw]
    exact rel_mul (F.small i.1) (G.small i.2) he hδ (hx _) (hy _)
  have hf : R*V ≤ 3*(R*V) := by linarith [mul_nonneg hr hv]
  refine ⟨overlay F G h d hs,⟨⟨H.u*J.u,H.l*J.u-(H.u*J.u-H.u*J.l),
    cross H.x J.x,cross H.y J.x-(cross H.x J.x-cross H.x J.y),?_,?_,
    hu.relax hf,(hl.sub (hu.sub hq)).relax hf,?_,?_⟩⟩⟩
  · intro n
    rw [allow_mul]
    exact mul_le_mul (H.high n) (J.high n) (mark_nn _) ((mark_nn _).trans (H.high n))
  · intro n
    rw [allow_mul,Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply]
    have ha : 0 ≤ allow A S n := mark_nn _
    have hp := ha.trans (H.high n)
    have hj : 0 ≤ J.u n := (mark_nn _).trans (J.high n)
    nlinarith only [mul_le_mul_of_nonneg_right (H.low n) hj,
      mul_le_mul_of_nonneg_left (J.low n) hp,
      mul_nonneg (sub_nonneg.mpr (H.high n)) (sub_nonneg.mpr (J.high n))]
  · intro i
    refine (hm H.above J.above i).trans ?_
    rw [hw]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro i
    let a := cross H.y J.x i
    let b := cross H.x J.x i
    let c := cross H.x J.y i
    let w := cross F.w G.w i
    change ‖a-(b-c)-w‖ ≤ _
    rw [show a-(b-c)-w=(a-w)-((b-w)-(c-w)) by ring]
    refine (norm_sub_le ..).trans ((add_le_add (hm H.below J.above i)
      ((norm_sub_le ..).trans (add_le_add (hm H.above J.above i)
        (hm H.above J.below i)))).trans_eq ?_)
    ring

end Modular

end PowerClasses
