module

public import FormPrimes.Power.PickSample

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings
open Draws Real
variable {s : Settings} {P S E : Finset ℕ} {t M : ℕ} {C C' : ℝ}

theorem Supply.pair (g : s.Supply P S) (h : s.Space)
    (c : s.Loss C) (i : s.Input E P t C C') (R : Assignment s.m s.J S)
    (X : Match (P \ S) M s.d) (hQ : grid S s.n ∣ M)
    (hm : ResidualCover E t M s.a s.depth) :
    ∃ (v : ℕ) (A : Pattern s.D s.m s.n s.J s.H t v) (u : ℕ),
      A.coef = X.coeff s.D ∧ PrimeProduct P v ∧ PrimeProduct P u ∧
      (∀ p ∈ X.X, ¬p ∣ u) ∧ A.Sized u s.L ∧ A.Good u ∧ A.screen.compatible E s.J M u ∧
      ∀ b, s.m ≤ A.z b u ∧ R.fits s.n (A.z b u) v s.H := by
  have hp' : P \ S ⊆ window s.Z := sdiff_subset.trans i.window
  have hu : X.X ∪ X.Y ⊆ P \ S := union_subset X.left X.right
  have hp (p) (hp : p ∈ S) : ¬p ∣ t*X.coeff s.D true ∧ s.D < p ∧ s.H < p ∧
      Lines.expense s.D s.J (s.n*s.J) s.H < p := by
    have hw := inWindow (i.window (g.1 hp))
    refine ⟨fun hd => (hw.1.dvd_mul.mp hd).elim (i.free p (g.1 hp)).1
      (fun hd' => (mem_sdiff.mp (hu ((X.product hp' _ _).2 p hw.1 hd'))).2 hp),?_,?_,?_⟩
    · exact_mod_cast h.degree_lt.trans_le hw.2.1
    · exact_mod_cast h.low.trans_le hw.2.1
    · exact_mod_cast h.enough.trans_le hw.2.1
  obtain ⟨x,y,hx,hy,hfit⟩ := R.prescribe h.exponent h.degree h.hJ h.window hp
  obtain ⟨v,hv,he,hv',hc⟩ := g.secondary h c i.window X hy
  let A : Pattern s.D s.m s.n s.J s.H t v :=
    ⟨X.coeff s.D,fun b => (X.product hp' _ b).1,i.start,hv.1,h.degree,
      s.N,s.time,h.limit,h.start_time,h.slots⟩
  have hn : 0 < s.n := by have := h.exponent; omega
  have f : R.fits s.n (A.z true x) v s.H := R.move hfit hn Nat.ModEq.rfl he
  have f' (b : Bool) : R.fits s.n (A.z b x) v s.H := by
    cases b
    · refine R.move f hn (Nat.ModEq.of_dvd hQ ?_) Nat.ModEq.rfl
      change t*X.coeff s.D true*x^s.D ≡ t*X.coeff s.D false*x^s.D [MOD M]
      rw [X.left_pos h.degree,X.right_pos]
      exact X.congruent h.degree x t
    exact f
  obtain ⟨u,hu,hu',hl,hg,ha,hr⟩ := g.pick h c i X A rfl rfl rfl hv hv' hc hm hx f'
  exact ⟨v,A,u,rfl,hv,hu,hu',hl,hg,ha,hr⟩

end Modular.Settings

end PowerClasses
