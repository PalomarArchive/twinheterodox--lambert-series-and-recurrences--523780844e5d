module

public import FormPrimes.Power.Orbit

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

def PrimeProduct (P : Finset ℕ) (v : ℕ) :=
  0 < v ∧ ∀ p : ℕ, p.Prime → p ∣ v → p ∈ P

variable {f g : ℕ → ℤ} {P : Finset ℕ} {r L n u v p k b j : ℕ}

theorem PrimeProduct.mul (hu : PrimeProduct P u) (hv : PrimeProduct P v) : PrimeProduct P (u*v) :=
  ⟨Nat.mul_pos hu.1 hv.1,fun p hp h => (hp.dvd_mul.mp h).elim (hu.2 p hp) (hv.2 p hp)⟩

theorem PrimeProduct.single (hp : p ∈ P) (hh : p.Prime) : PrimeProduct P p :=
  ⟨hh.pos,fun _ hq hd => ((Nat.prime_dvd_prime_iff_eq hq hh).mp hd).symm ▸ hp⟩

theorem PrimeProduct.induct {Q : ℕ → Prop} (hv : PrimeProduct P v)
    (ho : Q 1) (hm : ∀ p ∈ P, ∀ w, PrimeProduct P w → Q w → Q (p*w)) : Q v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases h : v = 1
    · rwa [h]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have he := hv.2 p hp hd
    obtain ⟨w,rfl⟩ := hd
    have hw := Nat.pos_of_mul_pos_left hv.1
    have hi : PrimeProduct P w := ⟨hw,fun q hq h => hv.2 q hq (h.trans (dvd_mul_left ..))⟩
    exact hm p he w hi (ih w (lt_mul_of_one_lt_left hw hp.one_lt) hi)

theorem Flat.repeated (h : Flat f P r L) (hp : p ∈ P)
    (ht : 0 < p) (hn : 0 < n) (hl : (p^r)^k*n ≤ L) :
    step ((p^r)^k) f n = (k:ℤ) * step (p^r) f n := by
  induction k generalizing n with
  | zero => simp [step]
  | succ k ih =>
    rw [pow_succ,mul_assoc] at hl
    have hh := ih (Nat.mul_pos (pow_pos ht _) hn) hl
    have he : step ((p^r)^(k+1)) f n =
        step ((p^r)^k) f (p^r*n) + step (p^r) f n := by
      simp only [step,pow_succ,mul_assoc]
      ring
    rw [he,hh]
    by_cases hk : k = 0
    · simp [hk]
    have h1 : p^r ≤ (p^r)^k := le_self_pow₀ (pow_pos ht _) hk
    rw [h p hp n hn ((Nat.mul_le_mul_right _ h1).trans hl),Nat.cast_succ]
    ring

theorem Flat.multiple (h : Flat f P r L) (hv : PrimeProduct P v)
    (hP : ∀ p ∈ P, Nat.Prime p) {q : ℤ}
    (hq : ∀ n : ℕ, 0 < n → n ≤ L → q ∣ f n)
    (hn : 0 < n) (hl : v^(r*k)*n ≤ L) :
    q*(k:ℤ) ∣ step (v^(r*k)) f n := by
  revert hl
  refine hv.induct (Q:=fun w => w^(r*k)*n ≤ L → q*(k:ℤ) ∣ step (w^(r*k)) f n) ?_ ?_
  · simp [step]
  · intro p hp w hw ih hl
    rw [mul_pow,mul_assoc] at hl
    have hpp := (hP p hp).pos
    have hw' := Nat.mul_pos (pow_pos hw.1 (r*k)) hn
    have h1 := (Nat.le_mul_of_pos_left _ (pow_pos hpp (r*k))).trans hl
    have h2 : q*(k:ℤ) ∣ step (p^(r*k)) f (w^(r*k)*n) := by
      by_cases hk : k = 0
      · simp [hk,step]
      have hs : p^r ≤ p^(r*k) := by
        rw [pow_mul]
        exact le_self_pow₀ (pow_pos hpp _) hk
      have hd := dvd_sub (hq _ (Nat.mul_pos (pow_pos hpp _) hw')
        ((Nat.mul_le_mul_right _ hs).trans hl)) (hq _ hw' h1)
      rw [pow_mul] at hl ⊢
      rw [h.repeated hp hpp hw' hl,mul_comm q]
      exact mul_dvd_mul_left _ hd
    have h3 := dvd_add h2 (ih h1)
    simp only [step,mul_pow,mul_assoc,sub_add_sub_cancel] at h3 ⊢
    exact h3

end PowerClasses
