module
public import FixedShifts.Sieve
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset Filter

def smooth (r b : ℕ) :=
  (Icc 1 (2^b)).filter fun n => n.primeFactors ⊆ Icc 1 r

variable {r n i b k W : ℕ}

theorem smooth_mem (h : n ∈ smooth r b) :
    0 < n ∧ n ≤ 2^b ∧ n.primeFactors ⊆ Icc 1 r :=
  ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(mem_Icc.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩

theorem exp_max (h : n ∈ smooth r b) (p : ℕ) : n.factorization p ≤ b := by
  by_cases hp : p.Prime
  · exact Nat.factorization_le_of_le_pow ((smooth_mem h).2.1.trans
      (Nat.pow_le_pow_left hp.two_le b))
  simp [Nat.factorization_eq_zero_of_not_prime n hp]

theorem exp_off (h : n ∈ smooth r b) {p : ℕ} (hp : p ∉ Icc 1 r) :
    n.factorization p = 0 := by
  by_cases pr : p.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => hp ((smooth_mem h).2.2 (Nat.mem_primeFactors.mpr
      ⟨pr,hd,(smooth_mem h).1.ne'⟩))
  exact Nat.factorization_eq_zero_of_not_prime n pr

theorem smooth_count (r b : ℕ) : #(smooth r b) ≤ (b+1)^r := by
  let f : ↥(smooth r b) → (↥(Icc 1 r) → Fin (b+1)) :=
    fun n p => ⟨n.val.factorization p.val,Nat.lt_succ_of_le (exp_max n.property _)⟩
  have hin : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (smooth_mem x.property).1.ne' (smooth_mem y.property).1.ne'
    intro p
    by_cases hp : p ∈ Icc 1 r
    · exact congrArg Fin.val (congrFun he ⟨p,hp⟩)
    exact (exp_off x.property hp).trans (exp_off y.property hp).symm
  simpa [Fintype.card_fun,Nat.card_Icc] using Fintype.card_le_of_injective f hin

def base (k : ℕ) := Nat.factorial (2*size k)
def supply (k b : ℕ) := base k ^ 2 * ∏ n ∈ smooth (2*size k) b, n

theorem supply_modulus (k b : ℕ) : Modulus (size k) (supply k b) := by
  constructor
  · exact Nat.mul_pos (pow_pos (Nat.factorial_pos _) _)
      (prod_pos fun _ h => (smooth_mem h).1)
  intro p hp hd
  rcases hp.dvd_or_dvd hd with ha|ha
  · exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow ha)
  obtain ⟨a,hh,hv⟩ := (hp.prime.dvd_finsetProd_iff id).mp ha
  exact (mem_Icc.mp ((smooth_mem hh).2.2
    (Nat.mem_primeFactors.mpr ⟨hp,hv,(smooth_mem hh).1.ne'⟩))).2

theorem base_dvd (h : 0 < n) (hn : n ≤ 2*size k) : n ∣ base k :=
  Nat.dvd_factorial h hn

theorem supply_pair {a : ℕ} (h : 0 < n) (hn : n ≤ 2*size k)
    (ha : 0 < a) (hb : a ≤ 2*size k) : n*a ∣ supply k b := by
  unfold supply
  rw [sq]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (base_dvd h hn) (base_dvd ha hb)) _

theorem supply_old {a : ℕ} (h : 0 < n) (hn : n ≤ 2*size k)
    (ha : a ∈ smooth (2*size k) b) : n*a ∣ supply k b :=
  mul_dvd_mul ((base_dvd h hn).trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
    (dvd_prod_of_mem id ha)

def ceilingExp (i : ℕ) := 8*i+5

theorem limit_ceiling (h : k ≤ i) : 2*limit k i ≤ 2^ceilingExp i := by
  rw [limit_eq,mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by unfold ceilingExp; omega)

theorem smooth_allowance (r : ℕ) (hi : 10 ≤ i) :
    #(smooth r (ceilingExp i)) ≤ (i+1)^(2*r) := by
  rw [pow_mul]
  exact (smooth_count _ _).trans (Nat.pow_le_pow_left (by unfold ceilingExp; nlinarith) _)

end FixedShifts.Screen
