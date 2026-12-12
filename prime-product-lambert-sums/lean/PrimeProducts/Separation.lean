module

public import PrimeProducts.Congruences

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open PrimePowersLambert

variable {S : Finset Node} {K J D a M n : ℕ} {m : Node → ℕ}

theorem Fit.affine (h : Fit S K J D a M n m) {t : Node} (ht : t ∈ S)
    {k : ℕ} (hk : K < k) : den D a t * (m t+k) = n + shift D a t k := by
  rw [← h.start t ht,mul_add,mul_comm _ k,← h.frame.shift_eq ht hk];ring

theorem Fit.avoid (h : Fit S K J D a M n m) {t : Node} (ht : t ∈ S)
    {k : ℕ} (hk : K < k) (hj : k ≤ J)
    {p : ℕ} (hp : p.Prime) (hw : p ∣ modulus S D a) : ¬ p ∣ m t + k := by
  intro hd
  obtain ⟨i,hi,hi'⟩ := prime_in_prod (R := fun x => den D a x ^ 2) hp hw
  have hu := hp.dvd_of_dvd_pow hi'
  have hl := h.frame.den_rough i p hp hu
  have h₁ : p ∣ n + shift D a t k := by
    rw [← h.affine ht hk]
    exact dvd_mul_of_dvd_right hd _
  have h₂ : p ∣ n + shift D a i k := by
    rw [← h.affine hi hk]
    exact dvd_mul_of_dvd_left hu _
  have hv := (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  have ha := hp.coprime_iff_not_dvd.mpr (mt (Nat.Prime.dvd_factorial hp).mp hl.not_ge)
  have he := Nat.ModEq.cancel_left_of_coprime ha ((hv.add_left_cancel' n).add_left_cancel' (k*a))
  have hh := he.eq_of_lt_of_lt ((h.frame.digit_lt ht hk hj).trans hl)
    ((h.frame.digit_lt hi hk hj).trans hl)
  have hi' : t = i := (h.frame.code k hj (.inr hk)).2 ht hi
    (by rw [h.frame.repr ht hk,h.frame.repr hi hk,hh])
  subst i
  exact h.clean t ht k hk hj p hp hu hd

theorem Fit.marked (h : Fit S K J D a M n m) {c t : Node} (hc : c ∈ S) (ht : t ∈ S)
    {k : ℕ} (hk : K < k) (hj : k ≤ J) {R : ℕ}
    (hr : R ∣ n + shift D a c (K+1)) (hb : R.Coprime (modulus S D a))
    (hs : ∀ p : ℕ, p.Prime → p ∣ R → ∀ i ∈ S, ∀ l, K < l → l ≤ J → shift D a i l < p)
    (hR : R ≠ 0) :
    (m t+k).primeFactors ∩ (modulus S D a * R).primeFactors =
      if t = c ∧ k = K+1 then R.primeFactors else ∅ := by
  have hd : den D a t ∣ modulus S D a :=
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans
      (dvd_prod_of_mem (fun i => den D a i ^ 2) ht)
  have h₁ (p : ℕ) (hp : p.Prime) (hv : p ∣ R) :
      p ∣ m t + k ↔ t = c ∧ k = K+1 := by
    constructor
    · intro he
      have hh : p ∣ n + shift D a t k := (h.affine ht hk) ▸ dvd_mul_of_dvd_right he (den D a t)
      have hz := (Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr (hv.trans hr)).symm
      exact h.frame.shift_inj ht hc hk hj (by omega) h.frame.range
        ((hz.add_left_cancel' n).eq_of_lt_of_lt (hs p hp hv t ht k hk hj)
          (hs p hp hv c hc _ (by omega) h.frame.range))
    rintro ⟨rfl,rfl⟩
    rw [← h.affine ht hk] at hr
    exact (hp.dvd_mul.mp (hv.trans hr)).resolve_left
      (fun hq => prime_conflict hb hp hv (hq.trans hd))
  ext p
  have hm : modulus S D a * R ≠ 0 := mul_ne_zero h.frame.modulus_pos.ne' hR
  have hn : m t+k ≠ 0 := by omega
  rw [mem_inter,Nat.mem_primeFactors,Nat.mem_primeFactors]
  by_cases hp : p.Prime
  · rw [hp.dvd_mul]
    have hv := h.avoid ht hk hj hp
    have he := h₁ p hp
    split_ifs <;> simp only [Nat.mem_primeFactors,notMem_empty] <;> tauto
  split_ifs <;> simp [Nat.mem_primeFactors,hp]

end PrimeProducts
