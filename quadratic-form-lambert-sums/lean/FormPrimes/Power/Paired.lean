module

public import FormPrimes.Power.ChoosePair

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular
open Real

theorem Pattern.contradict {D n J H m t u v L r b C M d I : ℕ} {Z : ℝ}
    {P S : Finset ℕ} {a : ℕ → ℤ} (A : Pattern D m n J H t v)
    (B : Patch a r L Z I) (X : Match (P \ S) M d) {R : Assignment m J S}
    (he : n = r*b) (hD : D = r*b^m) (hd : 0 < D)
    (ha : ∀ i, |a i| ≤ C) (hb : 2 ≤ b) (hw : AllWhole b (contribution a))
    (hm : 0 < m) (hJ : 4*m ≤ J) (hH : 4*J ≤ H)
    (hf : (L:ℝ)+H+4 ≤ (5/4:ℝ)^H) (hg : C*(4/5:ℝ)^J*(1-4/5)⁻¹ < 1/2)
    (hp : P ⊆ B.usable t) (hs : S ⊆ P) (hq : grid S n ∣ M)
    (ht : contribution B.g t = B.g t) (hn : B.g t ≠ 0) (hc : |B.g t| < (b:ℤ)^m)
    (hcoef : A.coef = X.coeff D) (hv : PrimeProduct P v) (hu : PrimeProduct P u)
    (hX : ∀ p ∈ X.X, ¬p ∣ u) (hl : A.Sized u L) (hgood : A.Good u)
    (hcomp : A.screen.compatible B.E J M u)
    (hfit : ∀ b, m ≤ A.z b u ∧ R.fits n (A.z b u) v H) : False := by
  subst n D
  have hp' : P ⊆ B.P := fun _ h => (B.eligible (hp h)).1
  have hz : A.z true u = X.plus (r*b^m) u t := by
    rw [Pattern.z,hcoef,X.left_pos hd]
  have hw' : A.z false u = X.minus (r*b^m) u t := by
    rw [Pattern.z,hcoef,X.right_pos]
  have read (s : Bool) := A.ready s ha hb hw hJ hH hf hg (hfit s).1 hl hgood
  have err (s : Bool) := A.errors hcomp s (hfit s).1
  apply B.impossible (R:=R) X (sdiff_subset.trans hp) (hs.trans hp') hq A.start ht hn hc
    hb hm (by omega) (hu.up hp') hX (hv.up hp')
  · rw [← hz];exact read true
  · rw [← hw'];exact read false
  · rw [← hz];exact (hfit true).2
  · rw [← hz];exact err true
  · rw [← hw'];exact err false

namespace Settings

theorem Supply.conflict {s : Settings} {P S : Finset ℕ} {r b t N : ℕ} {C C' : ℝ}
    {a : ℕ → ℤ} (B : Patch a r s.L s.Z s.errors)
    (g : s.Supply P S) (h : s.Space) (c : s.Loss C)
    (i : s.Input B.E P t C C') (z : s.Matchable)
    (he : s.n = r*b) (hD : s.D = r*b^s.m)
    (ha : ∀ i, |a i| ≤ N) (hb : 2 ≤ b) (hw : AllWhole b (contribution a))
    (hg : N*(4/5:ℝ)^s.J*(1-4/5)⁻¹ < 1/2)
    (hp : P ⊆ B.usable t) (ht : contribution B.g t = B.g t)
    (hn : B.g t ≠ 0) (hc : |B.g t| < (b:ℤ)^s.m) : False := by
  obtain ⟨M,hM,hq,hl,hm⟩ := z B.E i.count i.positive t i.start i.length _
    (grid_pos (g.1.trans i.window) _) (g.grid_size i.window h) _ g.base
  obtain ⟨X⟩ := match_exists hM hl
  obtain ⟨R⟩ := assign g.2.1 (fun p h' => (inWindow (i.window (g.1 h'))).1)
  obtain ⟨v,A,u,hcoef,hv,hu,hX,hsize,hgood,hcomp,hfit⟩ := g.pair h c i R X hq hm
  exact A.contradict B X he hD h.degree ha hb hw h.m h.many h.window h.far hg hp
    g.1 hq ht hn hc hcoef hv hu hX hsize hgood hcomp hfit

end Settings
end Modular

end PowerClasses
