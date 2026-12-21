module

public import FormPrimes.Power.Tally

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular
open Real

structure Screening (κ : Type) (D : ℕ) where
  keys : Finset κ
  row : κ → ℕ → RowPoly D
  H : ℕ
  L : ℕ
  t : ℝ
  pos : 0 < D
  time : 1 ≤ t
  large : 1 ≤ L
  enough : 4*(keys.card*(2*D)) ≤ L

namespace Screening
variable {κ : Type} {D p i : ℕ} {x : κ} (R : Screening κ D)

def cutoff (i : ℕ) := (R.L*i)^2
def depths (p : ℕ) := (Icc 1 R.H).filter fun i =>
  R.cutoff i < p ∧ log p ≤ R.t/(R.cutoff i:ℝ)^2
def rules : Rules := fun p =>
  (R.keys ×ˢ R.depths p).biUnion fun u => (R.row u.1 u.2).roots p
def primes := (Icc 1 ⌊exp R.t⌋₊).filter fun p => Nat.Prime p ∧ R.L^2 < p

theorem cutoff_le (hi : 1 ≤ i) : R.L^2 ≤ R.cutoff i :=
  Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hi) _

theorem cutoff_pos (hi : 1 ≤ i) : 1 ≤ R.cutoff i :=
  (one_le_pow₀ R.large).trans (R.cutoff_le hi)

theorem spec (hp : p ∈ R.primes) :
    p.Prime ∧ R.L^2 < p ∧ (p:ℝ) ≤ exp R.t ∧ log p ≤ R.t := by
  obtain ⟨h,hp,hl⟩ := mem_filter.mp hp
  have hh := (show (p:ℝ) ≤ ⌊exp R.t⌋₊ by exact_mod_cast (mem_Icc.mp h).2).trans
    (Nat.floor_le (exp_pos _).le)
  exact ⟨hp,hl,hh,(log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr hh⟩

theorem size (hp : p ∈ R.primes) :
    4*((R.rules p).card:ℝ) ≤ √p ∧ ((R.rules p).card:ℝ)^2*log p ≤ R.t := by
  have pp := (R.spec hp).1
  by_cases h : (R.depths p).Nonempty
  · let r := (R.depths p).max' h
    have hs : R.depths p ⊆ Icc 1 r := fun j hj =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,le_max' _ _ hj⟩
    have hm : r ∈ R.depths p := max'_mem _ _
    have hr := (mem_Icc.mp (hs hm)).1
    obtain ⟨ha,hb⟩ := (mem_filter.mp hm).2
    have hh : 4*(R.rules p).card ≤ R.L*r := by
      have h1 : (R.rules p).card ≤ (R.keys ×ˢ R.depths p).card*(2*D) :=
        by
          unfold rules
          apply card_biUnion_le_card_mul
          intro u _
          exact (R.row u.1 u.2).roots_card R.pos pp
      rw [card_product] at h1
      have h2 := (card_le_card hs).trans (show (Icc 1 r).card ≤ r by rw [Nat.card_Icc];omega)
      refine (Nat.mul_le_mul_left 4 (h1.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ h2)))).trans ?_
      exact le_trans (by apply le_of_eq;ring) (Nat.mul_le_mul_right r R.enough)
    have hx : 0 < (R.cutoff r:ℝ) := by exact_mod_cast R.cutoff_pos hr
    constructor
    · apply (le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast (Nat.pow_le_pow_left hh 2).trans ha.le
    · have he : (R.rules p).card ≤ R.cutoff r :=
        (show (R.rules p).card ≤ R.L*r by omega).trans
          (le_self_pow₀ (Nat.mul_pos R.large hr) (by decide : 2 ≠ 0))
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr he) _) (log_nonneg (by exact_mod_cast pp.one_le))).trans
          ((le_div_iff₀ (by positivity)).mp hb)
  · have ht := R.time
    simp [rules,not_nonempty_iff_eq_empty.mp h,show 0 ≤ R.t by linarith]

theorem legal : Legal R.rules R.primes 1 R.t := by
  refine ⟨?_,fun p hp => (R.spec hp).2.2.2,fun p hp => by simpa using (R.size hp).2⟩
  intro p hp
  have pp := (R.spec hp).1
  refine ⟨pp,?_,?_⟩
  · intro a ha
    obtain ⟨u,_,h⟩ := mem_biUnion.mp ha
    exact (R.row u.1 u.2).roots_unit p a h
  · have ht : (p.totient:ℝ) = p - 1 := by rw [Nat.totient_prime pp,Nat.cast_sub pp.pos];simp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
    rw [rate,ht,div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (R.size hp).1 (sqrt_nonneg (p:ℝ)),sq_sqrt (by positivity : (0:ℝ) ≤ p)]

theorem protect (hx : x ∈ R.keys) (hi : i ∈ Icc 1 R.H) :
    Protect R.rules R.primes (R.row x i) R.t (R.cutoff i) := by
  intro p pp hl ht
  have hp := (mem_Icc.mp hi).1
  have hc : (1:ℝ) ≤ R.cutoff i := by exact_mod_cast R.cutoff_pos hp
  have hh := ht.trans (div_le_self (zero_le_one.trans R.time) (one_le_pow₀ hc))
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.one_le,Nat.le_floor
    ((log_le_iff_le_exp (by exact_mod_cast pp.pos)).mp hh)⟩,pp,
    (R.cutoff_le hp).trans_lt hl⟩,?_⟩
  exact fun _ h => mem_biUnion.mpr ⟨(x,i),mem_product.mpr ⟨hx,mem_filter.mpr ⟨hi,hl,ht⟩⟩,h⟩

end Screening
end Modular

end PowerClasses
