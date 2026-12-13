module

public import LambertThree.Base

@[expose] public section
noncomputable section
namespace LambertThree.Frame
open PrimePairs Finset
open scoped Classical

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {K H M p : ℕ}
variable (s : Frame α β γ K H M)

abbrev Pos (α β γ : Type) (K H : ℕ) := ((α × β) × γ) × Fin (H-K)
def atPos (u : Pos α β γ K H) := s.loc (K+1+u.2.val) u.1
def forbidden := (s.step * gaps s.atPos).primeFactors

theorem inj : Function.Injective s.atPos := by
  intro i j he
  obtain ⟨hk,ht⟩ := s.separate (k := K+1+i.2.val) (l := K+1+j.2.val)
    (by omega) (by omega) (by omega) (by omega) he
  exact Prod.ext ht (Fin.ext (by omega))

theorem atPos_pos (i) : 0 < s.atPos i := by
  unfold atPos loc Network.loc ArrayData.shift
  omega

theorem safe (hp : p.Prime) (hn : p ∉ s.forbidden) :
    p.Coprime s.step ∧ p.Coprime (gaps s.atPos) := by
  have ht : ¬ p ∣ s.step * gaps s.atPos := fun hd => hn (Nat.mem_primeFactors.mpr
    ⟨hp,hd,(Nat.mul_pos s.step_pos (gaps_pos _)).ne'⟩)
  exact ⟨hp.coprime_iff_not_dvd.mpr (fun h => ht (dvd_mul_of_dvd_left h _)),
    hp.coprime_iff_not_dvd.mpr (fun h => ht (dvd_mul_of_dvd_right h _))⟩

variable {T : (α × β) × γ → Finset ℕ}

def active (T : (α × β) × γ → Finset ℕ) (x : (α × β) × γ → Bool) (p : ℕ) (i : Pos α β γ K H) : Prop :=
  i.2.val = 0 ∧ x i.1 = true ∧ p ∈ T i.1

theorem prescribe (hsep : Pairwise (Function.onFun Disjoint T))
    (hd : ∀ t, Disjoint (T t) s.forbidden) (x : (α × β) × γ → Bool)
    (hp : p.Prime) (hl : Fintype.card (Pos α β γ K H) < p) :

    ∃ r, ∀ n, n ≡ r [MOD p^3] → ∀ i,
      (p ∣ n+s.atPos i → active T x p i) ∧ (active T x p i → p^3 ∣ n+s.atPos i) := by
  by_cases h : ∃ i : Pos α β γ K H, active T x p i
  · obtain ⟨j,hj⟩ := h
    have hc := (s.safe hp (disjoint_left.mp (hd j.1) hj.2.2)).2
    refine ⟨p^3-s.atPos j%p^3,?_⟩
    intro n hn i
    have hn' := (hn.add_right (s.atPos j)).trans (Nat.modEq_zero_iff_dvd.mpr
      (PrimeProducts.mod_neg _ _ (pow_pos hp.pos _)))
    constructor
    · intro hd'
      have hz := hn'.of_dvd (dvd_pow_self p (by decide : 3 ≠ 0))
      have hm := (Nat.ModEq.refl n).add_left_cancel ((Nat.modEq_zero_iff_dvd.mpr hd').trans hz.symm)
      have hi := s.inj (separated_mod hp hc (dvd_refl _) i j hm)
      exact hi.symm ▸ hj
    intro hi
    have hu : i = j := by
      apply Prod.ext
      · by_contra hne
        exact disjoint_left.mp (hsep hne) hi.2.2 hj.2.2
      exact Fin.ext (hi.1.trans hj.1.symm)
    exact hu.symm ▸ (Nat.modEq_zero_iff_dvd.mp hn')
  obtain ⟨r,hr⟩ := miss s.atPos hl
  exact ⟨r,fun n hn i => ⟨fun hd' => (hr n
    (hn.of_dvd (dvd_pow_self _ (by decide : 3 ≠ 0))) i hd').elim,fun hi => (h ⟨i,hi⟩).elim⟩⟩

end LambertThree.Frame
