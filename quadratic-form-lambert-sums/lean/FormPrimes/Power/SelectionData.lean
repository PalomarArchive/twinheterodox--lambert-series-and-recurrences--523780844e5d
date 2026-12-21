module

public import FormPrimes.Power.Chosen

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings
open Draws Real
variable {s : Settings} {P S T E : Finset ℕ} {t M v u x : ℕ} {C C' : ℝ}

structure Input (s : Settings) (E P : Finset ℕ) (t : ℕ) (C C' : ℝ) : Prop where
  start : 0 < t
  length : (t:ℝ) ≤ s.Z^s.A
  divisors : (t.divisors.card:ℝ) ≤ room s.J
  count : E.card ≤ s.errors
  positive : ∀ e ∈ E, 0 < e
  window : P ⊆ window s.Z
  free : ∀ p ∈ P, ¬p ∣ t ∧ ∀ e ∈ E, ¬p ∣ e
  lift : Law.LiftBound s.D C'
  fits : C' ≤ room s.J
  weight : ∀ e : ℕ, 0 < e → Sieve.weight (4*s.D) e ≤ C*(e:ℝ)^(1/4:ℝ)

theorem Supply.errorBound (g : s.Supply P S) (h : s.Space)
    (c : s.Loss C) (i : s.Input E P t C C')
    (ht : T ⊆ P) (ht' : s.floor ≤ (T.card:ℝ))
    (hn : (T.card:ℝ)^s.k ≤ 2*(grid S s.n).totient*(slice T s.k (grid S s.n) x).card) :
    ErrorBound T (grid S s.n) s.k s.ell s.a s.D x (s.Z^s.level) s.Z s.B s.σ C := by
  have hp : (0:ℝ) < T.card := c.base.trans_le ht'
  refine ⟨ht.trans i.window,h.hz,card_pos.mp (by exact_mod_cast hp),c.digits,c.height,
    c.threshold,c.cap,h.degree,c.positive.le,c.small,i.weight,c.medium,?_,hn⟩
  have hh := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.totient_le _)).trans (g.grid_size i.window h)
  refine le_trans ?_ (c.big.trans ?_)
  · gcongr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.base.le ht' _) c.small

theorem Supply.errorData (g : s.Supply P S) (h : s.Space)
    (c : s.Loss C) (i : s.Input E P t C C')
    (ht : T ⊆ P) (A : Pattern s.D s.m s.n s.J s.H t v)
    (hl : A.L = s.N) (ha : A.time = s.time)
    (hc : ∀ b, PrimeProduct P (A.coef b)) (hv : PrimeProduct P v)
    (hm : ResidualCover E t M s.a s.depth) :
    A.screen.ErrorData T E (grid S s.n) s.k s.J s.a t M s.σ := by
  have hu (e : ℕ) (he : e ∈ E) (p : ℕ) (hp : p ∈ P) : p.Coprime e :=
    (inWindow (i.window hp)).1.coprime_iff_not_dvd.mpr ((i.free p hp).2 e he)
  refine ⟨h.window,i.positive,?_,fun e he p hp => hu e he p (ht hp),
    A.leaders (fun e he b => ((hc b).coprime (fun p hp => (i.free p hp).2 e he)).symm)
    (fun e he => (hv.coprime (fun p hp => (i.free p hp).2 e he)).symm),?_,?_⟩
  · exact fun e he => Nat.coprime_prod_right_iff.mpr fun p hp =>
      (hu e he _ (g.1 hp)).symm.pow_right _
  · change s.nodes * (4*(s.J:ℝ) * (E.card*s.σ)) ≤ exp (-512*√A.time)/4
    rw [ha]
    refine le_trans ?_ c.loss
    have := c.small
    have := i.count
    gcongr
  · simpa only [Pattern.screen,Screening.cutoff,hl,ha,depth] using And.intro hm c.cover

end Modular.Settings

end PowerClasses
