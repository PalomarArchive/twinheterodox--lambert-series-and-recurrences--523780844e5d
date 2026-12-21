module

public import FormPrimes.Power.Sizing

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Data.Plan.Range
open Real Sieve
variable {a : ℕ → ℤ} {b r : ℕ} {d : Data a b r} {p : Plan} {x C : ℝ}
variable (v : p.Range d x)
include v

theorem total (hy : 16 ≤ p.y) (hj : (p.J:ℝ)^7 ≤ p.y)
    (hu : exp (512*√p.time) ≤ p.y) :
    ((p.run d).nodes:ℝ)*16*(p.run d).J*exp (512*√(p.run d).time) ≤ p.y^3 := by
  have hm : ((p.run d).nodes:ℝ) ≤ (p.J:ℝ)^6 := by
    exact_mod_cast (show (p.run d).nodes ≤ p.J^6 from v.design.nodes)
  change _*16*(p.J:ℝ)*exp (512*√p.time) ≤ _
  calc
    _ ≤ (p.J:ℝ)^6*16*p.J*exp (512*√p.time) := by gcongr
    _ = (p.J:ℝ)^7*16*exp (512*√p.time) := by ring
    _ ≤ p.y*p.y*p.y := by gcongr
    _ = p.y^3 := by ring

theorem count (hc : 1 ≤ C) (hC : C ≤ x) (hb : (p.run d).Bottom)
    (he : (p.run d).SmallErrors x p.y d.C) (hs : (p.run d).Saves p.q)
    (H : LargeSieve C)
    (ha : p.Z < ((hits (light a d.R) (p.Z^d.A)).card:ℝ))
    {Y : ℝ} (hY : p.Z^(p.run d).K ≤ Y) :
    ((few a r p.Z Y p.y).card:ℝ) < 4*p.floor := by
  have h := v.applicable hc hC hb he hs
  have hw := h.count H hc ha (u:=p.y) rfl hY
  have g := v.scale
  have ht := Upper.nat (he.errors.trans he.bounded)
  have hn := g.n
  have h1 := g.below ((ht.succ g.two).mul v.power) (by omega)
  have h2 := g.below (ht.mul v.power) (by omega)
  exact hw.trans (by change _ < 4*(p.run d).floor;linarith)
end Modular.Data.Plan.Range
end PowerClasses
