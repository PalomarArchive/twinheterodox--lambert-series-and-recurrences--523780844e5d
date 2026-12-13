module

public import PrimePairs.Base

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {p : ℕ}

theorem miss (f : ι → ℕ) (hp : Fintype.card ι < p) :
    ∃ r, ∀ n, n ≡ r [MOD p] → ∀ i, ¬ p ∣ n + f i := by
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image fun i => f i % p).card < (range p).card from
      card_image_le.trans_lt (by rw [card_univ,card_range];exact hp))
  refine ⟨p-a%p,?_⟩
  intro n h i hd
  have hh := Nat.modEq_zero_iff_dvd.mpr (PrimeProducts.mod_neg a p (by omega))
  have he := (Nat.modEq_zero_iff_dvd.mpr hd).trans hh.symm
  have hm : f i % p = a := Eq.trans (h.add_left_cancel he)
    (Nat.mod_eq_of_lt (mem_range.mp ha))
  exact hn (mem_image.mpr ⟨i,mem_univ _,hm⟩)

theorem pin (f : ι → ℕ) (hi : Function.Injective f) (hp : p.Prime)
    (hc : p.Coprime (gaps f)) (j : ι) :
    ∃ r, ∀ n, n ≡ r [MOD p] → ∀ i, p ∣ n + f i ↔ i = j := by
  refine ⟨p-f j%p,?_⟩
  intro n h i
  have hh := Nat.modEq_zero_iff_dvd.mpr (PrimeProducts.mod_neg (f j) p hp.pos)
  have he := (h.add_right (f j)).trans hh
  exact ⟨fun hd => hi (separated_mod hp hc (dvd_refl _) i j ((Nat.ModEq.refl n).add_left_cancel
    ((Nat.modEq_zero_iff_dvd.mpr hd).trans he.symm))),by rintro rfl; exact Nat.modEq_zero_iff_dvd.mp he⟩

namespace Network
variable {α β : Type} [Fintype α] [Fintype β] {K H M : ℕ}
variable (s : Network α β K H M)

abbrev Pos (α β : Type) (K H : ℕ) := (α × β) × Fin (H-K)
def atPos (u : Pos α β K H) := s.loc (K+1+u.2.val) u.1
def forbidden := (s.step * gaps s.atPos).primeFactors

theorem inj : Function.Injective s.atPos := by
  intro i j he
  obtain ⟨hk,ht⟩ := s.separate (k := K+1+i.2.val) (l := K+1+j.2.val)
    (by omega) (by omega) (by omega) (by omega) he
  exact Prod.ext ht (Fin.ext (by omega))

theorem atPos_pos (i) : 0 < s.atPos i := by
  unfold atPos loc ArrayData.shift
  omega

theorem safe (hp : p.Prime) (hn : p ∉ s.forbidden) :
    p.Coprime s.step ∧ p.Coprime (gaps s.atPos) := by
  have ht : ¬ p ∣ s.step * gaps s.atPos := fun hd => hn (Nat.mem_primeFactors.mpr
    ⟨hp,hd,(Nat.mul_pos s.step_pos (gaps_pos _)).ne'⟩)
  exact ⟨hp.coprime_iff_not_dvd.mpr (fun h => ht (dvd_mul_of_dvd_left h _)),
    hp.coprime_iff_not_dvd.mpr (fun h => ht (dvd_mul_of_dvd_right h _))⟩

variable {T : α × β → Finset ℕ}

def active (T : α × β → Finset ℕ) (x : α × β → Bool) (p : ℕ) (i : Pos α β K H) : Prop :=
  i.2.val = 0 ∧ x i.1 = true ∧ p ∈ T i.1

theorem prescribe (hsep : Pairwise (Function.onFun Disjoint T))
    (hd : ∀ t, Disjoint (T t) s.forbidden) (x : α × β → Bool)
    (hp : p.Prime) (hl : Fintype.card (Pos α β K H) < p) :
    ∃ r, ∀ n, n ≡ r [MOD p] → ∀ i, p ∣ n + s.atPos i ↔ active T x p i := by
  by_cases h : ∃ i : Pos α β K H, active T x p i
  · obtain ⟨j,hj⟩ := h
    have hc := (s.safe hp (disjoint_left.mp (hd j.1) hj.2.2)).2
    obtain ⟨r,hr⟩ := pin s.atPos s.inj hp hc j
    refine ⟨r,fun n hn i => (hr n hn i).trans ⟨by rintro rfl;exact hj,?_⟩⟩
    intro hi
    apply Prod.ext
    · by_contra hne
      exact disjoint_left.mp (hsep hne) hi.2.2 hj.2.2
    exact Fin.ext (hi.1.trans hj.1.symm)
  obtain ⟨r,hr⟩ := miss s.atPos hl
  exact ⟨r,fun n hn i => iff_of_false (hr n hn i) (fun hi => h ⟨i,hi⟩)⟩

end Network
end PrimePairs
