module

public import FormPrimes.Power.SelectionData

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings
open Draws Real
variable {s : Settings} {P S E : Finset ℕ} {t M v x : ℕ} {C C' : ℝ}

theorem Supply.pick (g : s.Supply P S) (h : s.Space)
    (c : s.Loss C) (i : s.Input E P t C C')
    (X : Match (P \ S) M s.d)
    (A : Pattern s.D s.m s.n s.J s.H t v)
    (hl : A.L = s.N) (ha : A.time = s.time)
    (he : A.coef = X.coeff s.D)
    (hv : PrimeProduct P v) (hv' : (v:ℝ) ≤ (2*s.Z)^s.w)
    (hv'' : ∀ p ∈ X.X ∪ X.Y, clearAt s.m s.J (s.n*s.J) s.H v p)
    (hm : ResidualCover E t M s.a s.depth)
    (hx : x.Coprime (grid S s.n)) {R : Assignment s.m s.J S}
    (hf : ∀ b, R.fits s.n (A.z b x) v s.H) :
    ∃ u : ℕ, PrimeProduct P u ∧ (∀ p ∈ X.X, ¬p ∣ u) ∧ A.Sized u s.L ∧
      A.Good u ∧ A.screen.compatible E s.J M u ∧
      ∀ b, s.m ≤ A.z b u ∧ R.fits s.n (A.z b u) v s.H := by
  obtain ⟨T,ht,ht',hh,hd,hc⟩ := g.primary h i.window X hv.1 hv' hv''
  have htP := ht.trans sdiff_subset
  have hp := htP.trans i.window
  have hp' : P \ S ⊆ window s.Z := sdiff_subset.trans i.window
  have hs := g.1.trans i.window
  obtain ⟨hw,⟨law⟩⟩ := hh x hx
  have hz (u : Draws T s.k) (_ : u ∈ slice T s.k (grid S s.n) x) :=
    h.big A (limits hp h.hz u).1
  have fit (u : Draws T s.k) (hu : u ∈ slice T s.k (grid S s.n) x) (b : Bool) :
      R.fits s.n (A.z b (result u)) v s.H :=
    R.move (hf b) (by have := h.exponent;omega)
      (((mem_filter.mp hu).2.pow _).mul_left _) Nat.ModEq.rfl
  have sized (u : Draws T s.k) (_ : u ∈ slice T s.k (grid S s.n) x) :=
    h.sized A i.length hv' (he.symm ▸ X.upper hp' h.degree) (limits hp h.hz u).2
  have prod (b : Bool) : PrimeProduct (X.X ∪ X.Y) (A.coef b) := by
    rw [he];exact X.product hp' _ _
  have prod' (b : Bool) := (prod b).up ((union_subset X.left X.right).trans sdiff_subset)
  have cond := A.conditions (k:=s.k) (h:=x) hs hp (ha.symm ▸ h.end_time) c.positive
    (hl.symm ▸ h.cost) (ha.symm ▸ h.test) (by rw [hl,ha];exact h.test_log) h.width
  have td := A.data h.hJ h.low i.window hv prod'
    (fun b p hm' hd' => hv'' p ((prod b).2 p (inWindow (i.window hm')).1 hd'))
    (fun p h' => ⟨(inWindow (hp h')).1,hc _ h'⟩) hz fit sized h.places i.lift h.slack
    (hl.symm ▸ h.fits) h.small i.fits h.tol i.divisors
  obtain ⟨u,hu,hu',hg⟩ := Screening.sample law cond td (g.errorBound h c i htP ht' hw)
    (g.errorData h c i htP A hl ha prod' hv hm)
  have pp := product hp u
  exact ⟨result u,pp.up htP,fun p hp hd' =>
    hd p hp (pp.2 p (inWindow (hp' (X.left hp))).1 hd'),sized _ hu,hg,hu',
    fun b => ⟨hz _ hu b,fit _ hu b⟩⟩

end Modular.Settings

end PowerClasses
