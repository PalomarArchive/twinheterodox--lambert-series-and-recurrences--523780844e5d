module

public import PrimeClasses.Packs

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset PrimePowersLambert
open PrimeProducts (Node Frame den off shift digit modulus mod_step prime_in_prod rough prime_conflict)

theorem coprime_small {D R : ℕ} (hr : rough D R) : R.Coprime D.factorial := by
  apply Nat.coprime_of_dvd'
  intro p hp h₁ h₂
  exact ((hr p hp h₁).not_ge ((Nat.Prime.dvd_factorial hp).mp h₂)).elim

theorem marked_den {D R a B u : ℕ} (hr : rough D R) (ha : a ≡ D.factorial*B [MOD R])
    (hu : u < B) (hb : 2*B ≤ D) : R.Coprime (a+D.factorial*u) := by
  apply Nat.coprime_of_dvd'
  intro p pp hd hv
  have hh := ((ha.add_right _).dvd_iff hd).mp hv
  rw [← mul_add] at hh
  have hn := (pp.dvd_mul.mp hh).resolve_left fun hm => prime_conflict (coprime_small hr) pp hd hm
  have := Nat.le_of_dvd (by omega : 0 < B+u) hn
  have := hr p pp hd
  omega

structure Marks (S : Finset Node) (K J D a B R : ℕ) : Prop where
  frame : Frame S K J D a
  wide : (J+1)*B ≤ D
  code : ∀ k, k ≤ J → (k=0 ∨ K < k) → uniqueDigits B k S
  large : rough D R
  residue : a ≡ D.factorial*B [MOD R]

variable {S : Finset Node} {K J D a B R n : ℕ}

theorem Marks.coprime (h : Marks S K J D a B R) : R.Coprime (modulus S D a) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro i hi
  have hb : i.1 < B := by simpa [projection] using ((h.code 0 (by omega) (.inl rfl)).1 i hi).2
  exact Nat.Coprime.pow_right _ (marked_den h.large h.residue hb
    ((Nat.mul_le_mul_right _ (by have := h.frame.range;omega : 2 ≤ J+1)).trans h.wide))

theorem Marks.sep (h : Marks S K J D a B R) {i j : Node} (hi : i ∈ S) (hj : j ∈ S)
    {k l : ℕ} (hk : K < k) (hk' : k ≤ J) (hl : K < l) (hl' : l ≤ J)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ R) (he : shift D a i k ≡ shift D a j l [MOD p]) :
    i = j ∧ k = l := by
  have hv (t) (m) : shift D a t m ≡ D.factorial*(m*B+digit m t) [MOD p] := by
    rw [mul_add,mul_left_comm D.factorial m B]
    exact ((h.residue.of_dvd hd).mul_left _).add_right _
  have h₁ := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr
    (fun hv' => prime_conflict (coprime_small h.large) hp hd hv'))
    (((hv i k).symm.trans he).trans (hv j l))
  have hb t (ht : t ∈ S) m (hm : K < m) (hm' : m ≤ J) :
      m*B+digit m t < (m+1)*B ∧ m*B+digit m t < p := by
    have hh := ((h.code m hm' (.inr hm)).1 t ht).2
    rw [h.frame.repr ht hm] at hh
    have ht' : digit m t < B := by exact_mod_cast hh
    have hh' : m*B+digit m t < (m+1)*B := by rw [Nat.succ_mul];omega
    exact ⟨hh',hh'.trans_le ((Nat.mul_le_mul_right B (Nat.succ_le_succ hm')).trans
      (h.wide.trans (h.large p hp hd).le))⟩
  obtain ⟨hi',hi''⟩ := hb i hi k hk hk'
  obtain ⟨hj',hj''⟩ := hb j hj l hl hl'
  have eq := h₁.eq_of_lt_of_lt hi'' hj''
  have hkl : k = l := by
    rcases lt_trichotomy k l with hx|hx|hx
    · have := Nat.mul_le_mul_right B (show k+1 ≤ l from hx)
      omega
    · exact hx
    have := Nat.mul_le_mul_right B (show l+1 ≤ k from hx)
    omega
  subst l
  exact ⟨(h.code k hk' (.inr hk)).2 hi hj
    (by rw [h.frame.repr hi hk,h.frame.repr hj hl,Nat.add_left_cancel eq]),rfl⟩

variable {ι : Type} {C : ι → Set ℕ} {M : ι → ℕ} {m : Node → ℕ}

theorem Fit.mark (h : Fit C S K J D a n M m) (hm : Marks S K J D a B R)
    {c t : Node} (hc : c ∈ S) (ht : t ∈ S) {k : ℕ} (hk : K < k) (hj : k ≤ J)
    (hr : R ∣ n + shift D a c (K+1)) (p : ℕ) (hp : p.Prime) (hv : p ∣ R) :
    p ∣ m t + k ↔ t = c ∧ k = K+1 := by
  constructor
  · intro he
    have hh : p ∣ n + shift D a t k := (h.affine ht hk) ▸ dvd_mul_of_dvd_right he (den D a t)
    have hz := (Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr (hv.trans hr)).symm
    exact hm.sep ht hc hk hj (by omega) h.frame.range hp hv (hz.add_left_cancel' n)
  rintro ⟨rfl,rfl⟩
  rw [← h.affine ht hk] at hr
  have hd : den D a t ∣ modulus S D a :=
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans
      (dvd_prod_of_mem (fun i => den D a i ^ 2) ht)
  exact (hp.dvd_mul.mp (hv.trans hr)).resolve_left
    (fun hq => prime_conflict hm.coprime hp hv (hq.trans hd))

end PrimeClasses
