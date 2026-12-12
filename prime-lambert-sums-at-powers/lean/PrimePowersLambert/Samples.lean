module

public import PrimePowersLambert.Tails

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def place (x U R j : ℕ) := x + U^2 * R^16 + U^2*j

def start (A U x R j : ℕ) (t : ℕ × ℕ × ℤ) : ℕ :=
  (place x U R 0-A*t.2.1)/dilation A t + U*(U/dilation A t)*j

def Sampled (g D A U x R : ℕ) (t : ℕ × ℕ × ℤ) : Prop :=
  0 < U ∧ U < R ∧ 16*g < R ∧ D ∣ A ∧ A ∣ U ∧ A ∣ x ∧
  t.2.1 ≤ 4*g*t.1 ∧ dilation A t ∣ U ∧ x ≡ A*t.2.1 [MOD dilation A t]

theorem sampled {g D A U x S R} (h : Plan g D A U x S)
    (hu : U < R) (hr : 16*g < R) {t} (ht : t ∈ S) : Sampled g D A U x R t :=
  ⟨h.2.2.2.2.1,hu,hr,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,
    (h.2.1 t ht).1,h.2.2.2.2.2.2.2.2.2.2.1 t ht⟩

theorem at_sample {g D A U x R t} (h : Sampled g D A U x R t) (j : ℕ) :
    dilation A t * start A U x R j t + A*t.2.1 = place x U R j ∧
    D ∣ start A U x R j t ∧ start A U x R j t ≡ start A U x R 0 t [MOD U] := by
  obtain ⟨hu,hur,hr,hda,hau,hax,hv,hq,hx⟩ := h
  let q := dilation A t
  have h₁ : A*t.2.1 ≤ place x U R 0 := by
    have hq' : A*t.1 ≤ U := le_trans (by unfold dilation;omega) (Nat.le_of_dvd hu hq)
    calc
      _ ≤ A*(4*g*t.1) := Nat.mul_le_mul_left _ hv
      _ = 4*g*(A*t.1) := by ring
      _ ≤ R^16*U^2 := Nat.mul_le_mul (le_trans (by omega : 4*g ≤ R) (Nat.le_self_pow (by decide) _))
        (hq'.trans (Nat.le_self_pow (by decide) _))
      _ ≤ _ := by unfold place;rw [mul_comm (R^16)];omega
  have h₂ : place x U R 0 ≡ A*t.2.1 [MOD q] := by
    have h₃ := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_pow hq (by decide : 2 ≠ 0)) (R^16))
    simpa only [place,mul_zero,add_zero] using hx.add h₃
  have h₄ : q ∣ place x U R 0-A*t.2.1 := h₂.symm.dvd'
  have h₅ : q*(U*(U/q)*j) = U^2*j := by
    rw [← mul_assoc,← mul_assoc,mul_comm q U,mul_assoc U q,
      Nat.mul_div_cancel' hq,sq]
  have he : q * start A U x R j t + A*t.2.1 = place x U R j := by
    change q * ((place x U R 0-A*t.2.1)/q + U*(U/q)*j) + _ = _
    rw [mul_add,Nat.mul_div_cancel' h₄,h₅,add_right_comm,Nat.sub_add_cancel h₁]
    simp [place]
  refine ⟨he,?_,?_⟩
  · have ha : A ∣ place x U R j := by
      have hh := dvd_pow hau (by decide : 2 ≠ 0)
      exact dvd_add (dvd_add hax (dvd_mul_of_dvd_left hh _)) (dvd_mul_of_dvd_left hh _)
    rw [← he, ← Nat.dvd_add_iff_left (dvd_mul_right A t.2.1)] at ha
    have hc : A.Coprime q := by
      apply Nat.Coprime.of_dvd_left (dvd_mul_right A t.1)
      unfold q dilation;rw [Nat.coprime_add_self_right];exact Nat.coprime_one_right _
    exact hda.trans (hc.dvd_of_dvd_mul_left ha)
  simp only [start,mul_zero,add_zero,mul_assoc,Nat.ModEq,Nat.add_mul_mod_self_left]

theorem translate_free {g D A U x R t} (hs : Sampled g D A U x R t)
    {J c} (hc : Regular D J c) (j k : ℕ) (hk : 0 < k) :
    digit c (start A U x R j t+k) - digit c (start A U x R 0 t+k) =
    free U c (dilation A t*(start A U x R j t+k)) k -
    free U c (dilation A t*(start A U x R 0 t+k)) k := by
  have h := at_sample hs j
  have hq := hs.2.2.2.2.2.2.2.1
  have he : ∀ p ∈ U.primeFactors, (p ∣ start A U x R j t+k ↔ p ∣ start A U x R 0 t+k) :=
    fun p hp => (h.2.2.add_right k).dvd_iff (Nat.dvd_of_mem_primeFactors hp)
  rw [free_digit D U _ _ _ J c hc hs.1 h.2.1 hq hk,
    free_digit D U _ _ _ J c hc hs.1 (at_sample hs 0).2.1 hq hk]
  have hf := sum_congr (s₁ := U.primeFactors) (f := fun p =>
    if p ∣ start A U x R j t+k then c p k else 0) (g := fun p =>
    if p ∣ start A U x R 0 t+k then c p k else 0) rfl (fun p hp => by simp only [he p hp])
  rw [hf,add_sub_add_right_eq_sub]

end PrimePowersLambert
