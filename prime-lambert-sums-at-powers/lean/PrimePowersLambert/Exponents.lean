module

public import SparseLambert.Rational
public import PrimePowersLambert.Definitions

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset SparseLambert

def liftWeight (j : ℕ) (a : ℕ → ℤ) (e : ℕ) : ℤ :=
  if j ∣ e then primePart a (e/j) else 0

def aggregate (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (e : ℕ) : ℤ :=
  ∑ j ∈ I, liftWeight j (a j) e

theorem lifted (j p : ℕ) (a : ℕ → ℤ) (hj : 0 < j) :
    liftWeight j a (j*p) = primePart a p := by
  simp [liftWeight,Nat.mul_div_cancel_left _ hj]

theorem missing (j e : ℕ) (a : ℕ → ℤ) (he : e ∉ Set.range (j*·)) :
    liftWeight j a e = 0 := by
  unfold liftWeight
  exact ite_eq_right (fun ⟨p,hp⟩ => he ⟨p,hp.symm⟩)

theorem lift_summable (j : ℕ) (a : ℕ → ℤ) (hj : 0 < j)
    (ha : Summable (mass (primePart a))) : Summable (mass (liftWeight j a)) := by
  have hinj : Function.Injective (j*·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hj h
  apply (hinj.summable_iff (fun e he => by simp [mass,missing j e a he])).mp
  have he : mass (liftWeight j a) ∘ (j*·) = fun p => mass (primePart a) p / j := by
    funext p; simp only [Function.comp_apply,mass,lifted j p a hj,Nat.cast_mul,div_div]
    rw [mul_comm]
  rw [he]
  exact ha.div_const _

theorem aggregate_mass (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (hI : ∀ j ∈ I, 0 < j)
    (ha : ∀ j ∈ I, Summable (mass (primePart (a j)))) :
    Summable (mass (aggregate I a)) := by
  have hs := summable_sum (f := fun j => mass (liftWeight j (a j)))
    (s := I) (fun j hj => lift_summable j (a j) (hI j hj) (ha j hj))
  refine Summable.of_nonneg_of_le (mass_pos _) (fun e => ?_) hs
  simp only [mass,aggregate,Int.cast_sum,div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

theorem separate (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (hI : ∀ j ∈ I, 0 < j)
    (j p : ℕ) (hj : j ∈ I) (hp : p.Prime) (hl : ∀ i ∈ I, i < p) :
    aggregate I a (j*p) = a j p := by
  unfold aggregate
  rw [sum_eq_single_of_mem j hj, lifted j p _ (hI _ hj), primePart,ite_eq_left hp]
  intro i hi hne
  unfold liftWeight primePart
  split
  next h =>
    split
    next hq =>
      have he := Nat.mul_div_cancel' h
      have hp' : p ∣ i * (j*p/i) := by rw [he];exact dvd_mul_left ..
      rcases hp.dvd_mul.mp hp' with l|l
      · exact ((hl i hi).not_ge (Nat.le_of_dvd (hI i hi) l)).elim
      have h₁ := (Nat.prime_dvd_prime_iff_eq hp hq).mp l
      rw [← h₁] at he
      exact (hne (Nat.eq_of_mul_eq_mul_right hp.pos he)).elim
    rfl
  rfl

theorem support_iff (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (hI : ∀ j ∈ I, 0 < j) :
    {e | aggregate I a e ≠ 0}.Finite ↔ stops I a := by
  constructor
  · intro h
    obtain ⟨M,hM⟩ := h.bddAbove
    obtain ⟨T,hT⟩ := I.finite_toSet.bddAbove
    refine ⟨M+T,fun p hp hpr j hj => ?_⟩
    have hl : ∀ i ∈ I, i < p := fun i hi => lt_of_le_of_lt (hT hi) (by omega)
    rw [← separate I a hI j p hj hpr hl]
    by_contra he
    have hm : j*p ≤ M := hM he
    have := Nat.le_mul_of_pos_left p (hI j hj)
    omega
  · rintro ⟨M,hM⟩
    obtain ⟨T,hT⟩ := I.finite_toSet.bddAbove
    apply (Set.finite_Iic (T*M)).subset
    intro e he;rw [Set.mem_Iic]
    by_contra! hl
    apply he
    apply sum_eq_zero
    intro j hj
    unfold liftWeight primePart
    split
    next h =>
      split
      next hh =>
        apply hM _ _ hh j hj
        by_contra! hc
        have hm := Nat.mul_le_mul (show j ≤ T from hT hj) hc
        rw [Nat.mul_div_cancel' h] at hm
        omega
      rfl
    rfl

end PrimePowersLambert
