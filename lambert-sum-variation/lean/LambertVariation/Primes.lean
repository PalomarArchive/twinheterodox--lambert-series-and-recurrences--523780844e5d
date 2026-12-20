module

public import LambertVariation.Bounds

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve Filter
open scoped Classical BigOperators

variable {k w R M P Q : ℕ} {y : ℝ}

structure Progression (A : Pattern k) (Q : ℕ) (y : ℝ) where
  α : ℤ
  Δ : ℤ
  ne : Δ ≠ 0
  step : (Q:ℤ) ∣ Δ
  small : (Δ.natAbs:ℝ) ≤ exp (4*y)
  p : Fin k → ℕ
  prime : ∀ i, (p i).Prime
  lower : ∀ i, exp (8*y) < p i
  upper : ∀ i, (p i:ℝ) ≤ exp (10*y)
  affine : ∀ i, (p i:ℤ) = α + Δ*A.u i

theorem Pattern.primes (A : Pattern k) (hrem : Removal) :
    ∀ᶠ y : ℝ in atTop, ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ exp (y/(2*speed k)) →
      Nonempty (Progression A Q y) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),A.find hrem,
    tendsto_exp_atTop.eventually (eventually_ge_atTop (↑A.ceiling:ℝ)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (↑(k+1):ℝ))]
    with y hy hf hu hk Q hq hq'
  obtain ⟨R,P,M,hm,hd,hm',hr,hp,c,_,z,hz,x,hn,hx⟩ := hf Q hq hq'
  let a := M*A.costAt (point x)
  let Δ := (M:ℤ)*((total (point x):ℤ)-z)
  have hΔ : Δ ≠ 0 := mul_ne_zero (by positivity) (sub_ne_zero.mpr (by exact_mod_cast hn))
  have hlow := space hm' hu hr
  have ha : (a:ℝ) ≤ exp (4*y) :=
    (show (a:ℝ) ≤ ↑(M*(A.ceiling*R)) by
      exact_mod_cast Nat.mul_le_mul_left M (A.cost_le x)).trans hlow
  have hsmall : (Δ.natAbs:ℝ) ≤ exp (4*y) := by
    refine le_trans ?_ (space hm' hk hr)
    rw [show Δ.natAbs = M*((total (point x):ℤ)-z).natAbs by
      simp only [Δ,Int.natAbs_mul,Int.natAbs_natCast]]
    have ht := total_le x
    have hz' := mem_range.mp hz
    rw [add_mul,one_mul] at hz'
    exact_mod_cast Nat.mul_le_mul_left M (show ((total (point x):ℤ)-z).natAbs ≤ (k+1)*R by
      rw [add_mul,one_mul];omega)
  let p := fun i => (A.form c M z i).testAt (point x)
  have hlarge (i) : exp (8*y) < p i := (mem_filter.mp (hx i)).2
  refine ⟨⟨(c:ℤ)-a,Δ,hΔ,dvd_mul_of_dvd_left (by exact_mod_cast hd) _,hsmall,p,
    fun i => Nat.prime_of_mem_primesLE (mem_filter.mp (hx i)).1,hlarge,
    fun i => (Nat.cast_le.mpr (Nat.le_of_mem_primesLE (mem_filter.mp (hx i)).1)).trans hp,?_⟩⟩
  intro i
  have he : p i = ((c:ℤ)-a+Δ*A.u i).natAbs := by
    simp only [p,Linear.testAt,A.equation,a,Nat.cast_mul,Δ]
  have hg : (↑(Δ*A.u i).natAbs:ℝ) ≤ exp (5*y) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,show 5*y=4*y+y by ring,exp_add]
    exact mul_le_mul hsmall ((Nat.cast_le.mpr (A.u_le i)).trans hu) (by positivity) (by positivity)
  have hbig : exp (4*y)+exp (5*y) ≤ exp (8*y) := by
    conv_rhs => rw [show 8*y=5*y+3*y by ring,exp_add]
    nlinarith [exp_pos (5*y),exp_le_exp.mpr (show 4*y ≤ 5*y by linarith),
      add_one_le_exp (3*y)]
  have hb : a+(Δ*A.u i).natAbs < p i := by
    exact_mod_cast ((add_le_add ha hg).trans hbig).trans_lt (hlarge i)
  omega

end LambertVariation.Mesh
