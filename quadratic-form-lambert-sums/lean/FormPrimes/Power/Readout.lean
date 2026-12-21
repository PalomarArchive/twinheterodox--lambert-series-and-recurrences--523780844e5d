module

public import FormPrimes.Power.Patterns

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Pattern
variable {D m n J H t v u i j e b r L C : ℕ} {a : ℕ → ℤ} {S : Finset ℕ}

theorem ready (A : Pattern D m (r*b) J H t v) (s : Bool)
    (ha : ∀ d, |a d| ≤ C) (hb : 2 ≤ b) (hw : AllWhole b (contribution a))
    (hm : 4*m ≤ J) (hJ : 4*J ≤ H) (hH : (L:ℝ)+H+4 ≤ (5/4:ℝ)^H)
    (hf : C*(4/5:ℝ)^J*(1-4/5)⁻¹ < 1/2)
    (hz : m ≤ A.z s u) (hL : A.Sized u L) (hg : A.Good u) :
    Ready a r b L J m (A.z s u) v := by
  have hm' : m ≤ J := by omega
  refine ⟨hz,readable ha hb hw hm ?_ hH ?_ hf,?_⟩
  · simpa only [primary] using (Nat.add_le_add_left (show J ≤ H by omega) _).trans
      (hL s m hm' 0 (Nat.zero_le _))
  · intro i hi hi'
    simpa only [primary] using A.bound hg s hz hm' (Nat.zero_le _) hi'
      (Or.inr ⟨rfl,rfl,hi⟩)
  intro j k hj
  have hj' := hj.2.1
  have he := Nat.mul_le_mul_left (r*b) (hj.2.2.2.2.trans hj')
  rw [← secondary]
  refine readable ha hb hw (Nat.mul_le_mul_left 4 hj')
    ((Nat.add_le_add_left hJ _).trans (hL s j hj' _ he)) hH
    (fun _ hi hi' => A.bound hg s hz hj' he hi' (Or.inl hi)) ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : J ≤ 4*J))
    (Nat.cast_nonneg C)) (by norm_num)) hf

theorem free (A : Pattern D m n J H t v) {R : Assignment m J S} (s : Bool)
    (hz : m ≤ A.z s u) (h : R.fits n (A.z s u) v H)
    (hj : j ≤ J) (he : e ≤ n*J) (hi : i ≤ H) (hp : tail m J (s,j,e) i) :
    ((A.row (s,j,e) i).value u).natAbs.Coprime (grid S n) := by
  rw [A.abs_value s hz]
  rcases hp with hh|⟨hj',he',_⟩
  · exact Assignment.clear_tail h hz A.multiplier hj hh hi he
  change j = m at hj'
  change e = 0 at he'
  subst j e
  rw [primary]
  exact Assignment.clear_first h hj hz A.multiplier hi

theorem leaders (A : Pattern D m n J H t v) {E : Finset ℕ}
    (hc : ∀ e ∈ E, ∀ s, e.Coprime (A.coef s)) (hv : ∀ e ∈ E, e.Coprime v) :
    A.screen.cleanLeads E t J := by
  intro x _ _ _ d hd
  exact ⟨A.coef x.1*v^x.2.2,rfl,Nat.coprime_mul_iff_right.mpr
    ⟨hc d hd _,(hv d hd).pow_right _⟩⟩

end Modular.Pattern

end PowerClasses
