module

public import PrimeLambert.Cube
public import PrimeLambert.Tilt

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset


theorem near_one (s : Finset ℕ) (hs : s.Nonempty) (a b f : ℕ → ℝ) (u : ℝ)
    (hi : ∀ i ∈ s, Integral (a i + b i))
    (ha : avg s (fun j => |a j * (2*π) - (u + f j)|) +
      avg s (fun j => |b j * (2*π)|) ≤ 1/4) :
    3/4 ≤ avg s (fun j => cos (u + f j)) := by
  have h : avg s (fun _ => 1) - avg s (fun j => cos (u + f j)) ≤
      avg s (fun j => |a j * (2*π) - (u + f j)|) + avg s (fun j => |b j * (2*π)|) := by
    rw [← av_sub]
    have add (v z : ℕ → ℝ) : avg s v + avg s z = avg s (fun i => v i + z i) := by
      rw [avg, avg, avg, sum_add_distrib, mul_add]
    rw [add]; apply av_le; intro i hv
    obtain ⟨z, hz⟩ := hi i hv
    have h₁ := abs_cos_sub_cos_le ((a i + b i) * (2 * π)) (u + f i)
    rw [hz, cos_int_mul_two_pi, ← hz, add_mul, add_sub_right_comm] at h₁
    exact (le_abs_self _).trans (h₁.trans (abs_add_le ..))
  rw [av_const hs] at h
  linarith

theorem separated (s t P : Finset ℕ) (ht : t.Nonempty) (Z : ℕ → ℕ → ℝ) (u : ℝ)
    (f : ℕ → ℝ) (n : ℕ) (hn : Even (n+1)) (hind : Independent t P Z)
    (hsym : ∀ p ∈ P, SymmetricLaw t (Z p)) (hsmall : ∀ p ∈ P, ∀ i ∈ t, |Z p i| ≤ 1)
    (hv : 8 ≤ ∑ p ∈ P, moment t (Z p) 2)
    (hg : (∑ k ∈ range (n+2), gap s t f (total P Z) k) ≤ 1/8)
    (hm : ((n+1).factorial : ℝ)⁻¹ * moment t (total P Z) (n+1) ≤ 1/16) :
    avg s (fun j => cos (u + f j)) < 3/4 := by
  have hb : exp (-(1/4) * ∑ p ∈ P, moment t (Z p) 2) ≤ 1/3 := by
    apply (exp_le_exp.mpr (show -(1/4) * ∑ p ∈ P, moment t (Z p) 2 ≤ -2 by linarith)).trans
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2])
  have h₁ := (le_abs_self _).trans ((decay t P Z ht hind hsym hsmall u).trans hb)
  have h₂ := (le_abs_self _).trans (transfer s t f (total P Z) u n hn)
  linarith

theorem nonintegral (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J)
    (he : Estimates w) : ¬Integral (series (fun p => (w p : ℝ))) := by
  intro hi
  obtain ⟨s,t,V,P,σ,p,r,m,K,H,n,Z,u,hs,ht,hv,hp,_,hσ,hr,ha,hind,hl,hsmall,hv',hn,hg,hm⟩ := he
  have b := near_one s hs (fun j => full V σ w p (m j)) (fun j => penalty V σ w p (m j))
    (actual K H V P σ w p m) u (fun j _ => integer_cube w J hw hi V σ p (m j) hp) ha
  have hsym := fun q hq => symmetry t (Z q) K H V σ w q r hr (hl q hq)
  have hvar : ∑ q ∈ P, mass K H w q = ∑ q ∈ P, moment t (Z q) 2 :=
    sum_congr rfl fun q hq => (variance t (Z q) K H V σ w q hv hσ (hl q hq)).symm
  rw [hvar] at hv' hm
  have htop := top_moment t P Z ht hind hsym hsmall _ hm
  exact not_lt.mpr b (separated s t P ht Z u _ n hn hind hsym
    (fun q hq i hi => (hsmall q hq i hi).trans (by norm_num)) hv' hg htop)

end PrimeLambert
