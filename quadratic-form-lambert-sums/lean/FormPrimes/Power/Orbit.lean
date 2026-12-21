module

public import FormPrimes.Power.Abundance

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

/-- Exact symmetries up to a cutoff, only at the selected primes. -/
structure Orbit (g : ℕ → ℤ) (P : Finset ℕ) (r L : ℕ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  period : 0 < r
  fix : ∀ p ∈ P, ∀ n : ℕ, 0 < n → p^r*n ≤ L → g (p^r*n) = g n

variable {g f : ℕ → ℤ} {r L n u p d v : ℕ} {P : Finset ℕ}

theorem sub_divisors (hd : d ∣ n) (hn : 0 < n) : d.divisors ⊆ n.divisors :=
  fun _ h => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h).1.trans hd,hn.ne'⟩

def outside (g : ℕ → ℤ) (u n : ℕ) :=
  ∑ d ∈ n.divisors.filter (fun d => ¬ u ∣ d), g d

theorem Orbit.split (h : Orbit g P r L) (hp : p ∈ P)
    (hn : 0 < n) (hl : p^r*n ≤ L) :
    contribution g (p^r*n) - contribution g n = outside g (p^r) (p^r*n) := by
  have hu := pow_pos (h.prime p hp).pos r
  have hi : ∑ d ∈ n.divisors, g d =
      ∑ d ∈ (p^r*n).divisors.filter (fun d => p^r ∣ d), g d := by
    refine sum_bij (fun d _ => p^r*d) ?_ ?_ ?_ ?_
    · intro d hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hd).1,(Nat.mul_pos hu hn).ne'⟩,
        dvd_mul_right ..⟩
    · intro d _ e _ he
      exact Nat.eq_of_mul_eq_mul_left hu he
    · intro e he
      obtain ⟨hd,k,rfl⟩ := mem_filter.mp he
      exact ⟨k,Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hu).mp
        (Nat.mem_divisors.mp hd).1,hn.ne'⟩,rfl⟩
    · intro d hd
      exact (h.fix p hp d (Nat.pos_of_mem_divisors hd)
        ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1)).trans hl)).symm
  rw [contribution,contribution,hi,outside,sub_eq_iff_eq_add,add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem truncated (hp : p.Prime) (hr : 0 < r) (hn : 0 < n) (hu : 0 < u)
    (h : p^(r-1) ∣ n) (hd : u ∣ p^v) :
    outside g (p^r) (u*n) = outside g (p^r) n := by
  unfold outside
  congr 1
  ext d
  simp only [mem_filter,Nat.mem_divisors,(Nat.mul_pos hu hn).ne',hn.ne',ne_eq,
    not_false_eq_true,and_true]
  refine ⟨?_,fun h' => ⟨h'.1.trans (dvd_mul_left ..),h'.2⟩⟩
  rintro ⟨h1,h2⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h1
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (hx.trans hd)
  have hk : k + y.factorization p < r := by
    apply lt_of_not_ge
    intro hle
    apply h2
    have hyp := Nat.pos_of_dvd_of_pos hy hn
    rw [hp.pow_dvd_iff_le_factorization (Nat.mul_pos (pow_pos hp.pos _) hyp).ne',
      Nat.factorization_mul (pow_pos hp.pos _).ne' hyp.ne',Finsupp.add_apply,
      hp.factorization_pow,Finsupp.single_eq_same]
    exact hle
  refine ⟨?_,h2⟩
  have hyp := Nat.pos_of_dvd_of_pos hy hn
  apply (Nat.factorization_le_iff_dvd (Nat.mul_pos (pow_pos hp.pos _) hyp).ne' hn.ne').mp
  intro q
  rw [Nat.factorization_mul (pow_pos hp.pos _).ne' hyp.ne',Finsupp.add_apply,hp.factorization_pow]
  by_cases he : q = p
  · subst q
    rw [Finsupp.single_eq_same]
    exact (show k + y.factorization p ≤ r-1 by omega).trans
      ((hp.pow_dvd_iff_le_factorization hn.ne').mp h)
  rw [Finsupp.single_eq_of_ne he,zero_add]
  exact (Nat.factorization_le_iff_dvd hyp.ne' hn.ne').mpr hy q

def step (u : ℕ) (f : ℕ → ℤ) (n : ℕ) := f (u*n) - f n

def Flat (f : ℕ → ℤ) (P : Finset ℕ) (r L : ℕ) :=
  ∀ p ∈ P, ∀ n : ℕ, 0 < n → p^r*(p^r*n) ≤ L →
    step (p^r) f (p^r*n) = step (p^r) f n

theorem Orbit.flat (h : Orbit g P r L) : Flat (contribution g) P r L := by
  intro p hp n hn hl
  have hu := pow_pos (h.prime p hp).pos r
  rw [step,step,h.split hp (Nat.mul_pos hu hn) hl,
    h.split hp hn ((Nat.le_mul_of_pos_left _ hu).trans hl)]
  exact truncated (h.prime p hp) h.period (Nat.mul_pos hu hn) hu
    ((pow_dvd_pow p (Nat.sub_le r 1)).trans (dvd_mul_right ..)) (dvd_refl _)

end PowerClasses
