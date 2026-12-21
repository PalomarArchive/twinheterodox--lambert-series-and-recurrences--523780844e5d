module

public import FormPrimes.Power.Choices

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings
open Draws Real
variable {s : Settings} {P S : Finset ℕ} {t M v u : ℕ}

theorem Space.scale_shifts (h : s.Space) (hv : (v:ℝ) ≤ (2*s.Z)^s.w) :
    ((v^(s.n*s.J)*s.J+s.H:ℕ):ℝ) ≤ s.Z^s.K := by
  push_cast
  have hz := zero_lt_one.trans h.hz
  refine le_trans ?_ (h.scale.trans h.patch)
  gcongr
  exact le_add_of_nonneg_left (by positivity)

theorem Supply.primary (g : s.Supply P S) (h : s.Space)
    (hp : P ⊆ window s.Z) (X : Match (P \ S) M s.d)
    (hv : 0 < v) (hv' : (v:ℝ) ≤ (2*s.Z)^s.w)
    (hc : ∀ p ∈ X.X ∪ X.Y, clearAt s.m s.J (s.n*s.J) s.H v p) :
    ∃ T ⊆ P \ S, s.floor ≤ (T.card:ℝ) ∧ s.Works T (grid S s.n) s.k s.level ∧
      (∀ p ∈ X.X, p ∉ T) ∧ ∀ p ∈ T, clearAt s.m s.J (s.n*s.J) s.H v p := by
  let U := X.X ∪ X.Y
  let V := marked P (shifts v s.m s.n s.J s.H)
  let T := ((P \ S) \ U) \ V
  obtain ⟨q,hq⟩ := X.together
  have hu : U.card ≤ 2*s.d := by
    apply (card_union_le ..).trans
    rw [X.lsize,X.rsize,two_mul]
  have hw := shift_budget hp h.hz h.hJ hv ⟨q,hc q hq⟩ (h.scale_shifts hv')
  have hb : (P \ T).card ≤ s.budget := by
    have hs : P \ T ⊆ (S ∪ U) ∪ V := by
      intro p hh
      simp only [T,mem_sdiff,mem_union] at hh ⊢
      tauto
    refine (card_le_card hs).trans ((card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add g.2.1.le hu)) hw))
  have ht : T ⊆ P \ S := sdiff_subset.trans sdiff_subset
  have hh := g.2.2 T ht hb
  refine ⟨T,ht,hh.1,hh.2.2,fun p h' h'' =>
    (mem_sdiff.mp (mem_sdiff.mp h'').1).2 (mem_union_left _ h'),fun p h' => ?_⟩
  exact without_shifts (mem_sdiff.mpr ⟨sdiff_subset (ht h'),(mem_sdiff.mp h').2⟩)

theorem Space.sized (h : s.Space) (A : Pattern s.D s.m s.n s.J s.H t v)
    (ht : (t:ℝ) ≤ s.Z^s.A) (hv : (v:ℝ) ≤ (2*s.Z)^s.w)
    (hc : ∀ b, (A.coef b:ℝ) ≤ ((2*s.Z)^s.d)^s.D)
    (hu : (u:ℝ) ≤ (2*s.Z)^s.k) : A.Sized u s.L := by
  intro b j hj e he
  apply (start_size A.multiplier hj he).trans
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans ?_ h.scale
  unfold Pattern.z
  push_cast
  have := hc b
  have hz := zero_lt_one.trans h.hz
  gcongr

theorem Space.big (h : s.Space) (A : Pattern s.D s.m s.n s.J s.H t v)
    (hu : s.Z^s.k ≤ (u:ℝ)) (b : Bool) : s.m ≤ A.z b u := by
  have hz := h.low
  have hH := h.window
  have hj := h.hJ
  have hm : s.m ≤ u := by
    exact_mod_cast (Nat.cast_le (α:=ℝ) |>.mpr (by omega : s.m ≤ s.H)).trans
      (hz.le.trans ((le_self_pow₀ h.hz.le h.k.ne').trans hu))
  exact hm.trans ((Nat.le_self_pow h.degree.ne' _).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos A.start (A.live _))))

end Modular.Settings

end PowerClasses
