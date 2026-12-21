module

public import FormPrimes.Power.Rows

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

variable {a : ℕ → ℤ} {m J H D n u v z w r b L t k M C : ℕ} {S P W E : Finset ℕ} {Z : ℝ}

def avoidsErrors (E : Finset ℕ) (n J m z v M : ℕ) :=
  ∀ j e i, j ≤ J → e ≤ n*J → 0 < i → i ≤ 4*J →
    (j = m ∧ e = 0 ∧ i ≤ J ∨ ∃ k, legal m J j k ∧ e = n*k) →
    ∀ d ∈ E, d ∣ startAt z v m j e+i → d ∣ M

theorem same_errors (hz : m ≤ z) (hw : m ≤ w) (hv : 0 < v)
    (he : z ≡ w [MOD M]) (h1 : avoidsErrors E n J m z v M)
    (h2 : avoidsErrors E n J m w v M) : matchedErrors E n J m z w v := by
  intro j e i hj he' hi hi' h d hd
  have hx := (agree_row hz hw hv he j i e).dvd_iff (d:=d)
  exact ⟨fun ht => (hx (h1 _ _ _ hj he' hi hi' h d hd ht)).mp ht,
    fun ht => (hx (h2 _ _ _ hj he' hi hi' h d hd ht)).mpr ht⟩

namespace Patch

variable (B : Patch a r L Z C)

theorem difference {R : Assignment m J S} (hS : S ⊆ B.P) (hv : PrimeProduct B.P v)
    (hb : 2 ≤ b) (hm : 0 < m) (hJ : m ≤ J)
    (hz : Ready a r b L J m z v) (hw : Ready a r b L J m w v)
    (h1 : R.fits (r*b) z v H) (h2 : R.fits (r*b) w v H)
    (ha : matchedErrors B.E (r*b) J m z w v) :
    ¬(b:ℤ)^m ∣ contribution B.g z - contribution B.g w → False := by
  intro hC
  have he : Pair a B.g b (z-m) (w-m) J m := by
    refine B.readings hz.first.size hw.first.size ?_ hz.first.approx hw.first.approx
    intro i hi hi'
    simpa only [primary] using ha m 0 i hJ (Nat.zero_le _) hi (by omega)
      (Or.inl ⟨rfl,rfl,hi'⟩)
  apply B.orbit.contradiction hv hb hm hJ he
  · intro j hj hj' hne k hk hk'
    have hg : legal m J j k := ⟨hj,hj',hne,hk,hk'⟩
    have h3 := hz.other j k hg
    have h4 := hw.other j k hg
    refine ⟨B.readings h3.size h4.size ?_ h3.approx h4.approx,h3.size,h4.size,?_⟩
    · intro i hi hi'
      simpa only [secondary] using ha j (r*b*k) i hj' (Nat.mul_le_mul_left _
        (hk'.trans hj')) hi hi' (Or.inr ⟨k,hg,rfl⟩)
    exact fun _ hi hi' he' =>
      ⟨Assignment.force h1 hS B.orbit.period hb hz.big hv.1 hg hi hi' he',
       Assignment.force h2 hS B.orbit.period hb hw.big hv.1 hg hi hi' he'⟩
  rwa [Nat.sub_add_cancel hz.big,Nat.sub_add_cancel hw.big]

theorem impossible {R : Assignment m J S} (X : Match P M k)
    (hP : P ⊆ B.usable t) (hS : S ⊆ B.P) (hM : grid S (r*b) ∣ M)
    (ht : 0 < t) (hg : contribution B.g t = B.g t) (hn : B.g t ≠ 0)
    (hc : |B.g t| < (b:ℤ)^m) (hb : 2 ≤ b) (hm : 0 < m) (hJ : m ≤ J)
    (hu : PrimeProduct B.P u) (hu' : ∀ p ∈ X.X, ¬p ∣ u) (hv : PrimeProduct B.P v)
    (hz : Ready a r b L J m (X.plus (r*b^m) u t) v)
    (hw : Ready a r b L J m (X.minus (r*b^m) u t) v)
    (h1 : R.fits (r*b) (X.plus (r*b^m) u t) v H)
    (he1 : avoidsErrors B.E (r*b) J m (X.plus (r*b^m) u t) v M)
    (he2 : avoidsErrors B.E (r*b) J m (X.minus (r*b^m) u t) v M) : False := by
  have hr := B.orbit.period
  have he := X.congruent (Nat.mul_pos hr (pow_pos (show 0 < b by omega) m)) u t
  have hz' := hz.first.size
  have hw' := hw.first.size
  have h2 := R.move h1 (by positivity) (he.of_dvd hM) Nat.ModEq.rfl
  apply B.difference hS hv hb hm hJ hz hw h1 h2 (same_errors hz.big hw.big hv.1 he he1 he2)
  exact X.different B.orbit (fun _ h => (B.eligible (hP h)).1) ht
    (fun _ h => (B.eligible (hP h)).2.1) hg hn hc (by omega) hu hu'
    (by have := hz.big;omega) (by have := hw.big;omega)

end Patch
end PowerClasses
