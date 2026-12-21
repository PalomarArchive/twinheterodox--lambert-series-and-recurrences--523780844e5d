module

public import FormPrimes.Power.Sparse
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Real Filter Chebyshev
open scoped Classical

def support (a : ℕ → ℤ) (d : ℕ) := a d ≠ 0
def Unbounded (A : ℕ → Prop) : Prop := ∀ N : ℕ, ∃ d > N, A d

theorem divides_lcm {d r : ℕ} (hd : 0 < d) (hr : 0 < r)
    (h : ∀ p ∈ d.primeFactors, p^d.factorization p ≤ r) : d ∣ Nat.lcmUpto r := by
  apply (Nat.factorization_le_iff_dvd hd.ne' (Nat.lcmUpto_ne_zero r)).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto _ hp]
    by_cases hpd : p ∣ d
    · exact (Nat.le_log_iff_pow_le hp.one_lt hr.ne').mpr
        (h p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩))
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

theorem log_lcm (r : ℕ) : log (Nat.lcmUpto r) ≤ 7 * (r:ℝ) := by
  rw [← psi_eq_log_lcmUpto]
  exact (psi_le_const_mul_self (by positivity)).trans (mul_le_mul_of_nonneg_right
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) (by positivity))

structure Record (a : ℕ → ℤ) where
  t : ℕ
  p : ℕ
  pos : 0 < t
  nz : a t ≠ 0
  prime : p.Prime
  divides : p ∣ t
  bound : log t ≤ 7 * (↑(p ^ t.factorization p) : ℝ)
  center : contribution a t - contribution a (t/p) = a t

def Record.P {a : ℕ → ℤ} (r : Record a) := r.p ^ r.t.factorization r.p

theorem one_step {a : ℕ → ℤ} {t p r : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hpt : p ∣ t) (hr : 0 < r) (hlt : r < p^t.factorization p)
    (he : ∀ d, 0 < d → d < t → a d ≠ 0 → d ∣ Nat.lcmUpto r) :
    contribution a t - contribution a (t/p) = a t := by
  have hd := Nat.div_dvd_of_dvd hpt
  have hh := Nat.div_pos (Nat.le_of_dvd ht hpt) hp.pos
  have hsmall := Nat.div_lt_self ht hp.one_lt
  have hmem : t ∈ t.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,ht.ne'⟩
  have hsub : (t/p).divisors ⊆ t.divisors.erase t := by
    intro d h
    have h' := (Nat.mem_divisors.mp h).1
    exact mem_erase.mpr ⟨((Nat.le_of_dvd hh h').trans_lt hsmall).ne,
      Nat.mem_divisors.mpr ⟨h'.trans hd,ht.ne'⟩⟩
  have ha : contribution a (t/p) = ∑ d ∈ t.divisors.erase t, a d := by
    apply sum_subset hsub
    intro d h h'
    obtain ⟨hne,hd'⟩ := mem_erase.mp h
    have hdv := (Nat.mem_divisors.mp hd').1
    have hpos := Nat.pos_of_dvd_of_pos hdv ht
    by_contra hn
    have hdl := he d hpos (lt_of_le_of_ne (Nat.le_of_dvd ht hdv) hne) hn
    have hle := (Nat.factorization_le_iff_dvd hpos.ne' (Nat.lcmUpto_ne_zero r)).mpr hdl p
    rw [Nat.factorization_lcmUpto _ hp] at hle
    have hm : d.factorization p < t.factorization p :=
      lt_of_not_ge
        (fun h => (not_le_of_gt hlt) ((Nat.le_log_iff_pow_le hp.one_lt hr.ne').mp (h.trans hle)))
    apply h'
    apply Nat.mem_divisors.mpr
    refine ⟨(Nat.dvd_div_iff_mul_dvd hpt).mpr ?_, hh.ne'⟩
    apply (Nat.factorization_le_iff_dvd (mul_pos hp.pos hpos).ne' ht.ne').mp
    intro q
    rw [Nat.factorization_mul hp.ne_zero hpos.ne', Finsupp.add_apply]
    by_cases hq : p = q
    · subst q; rw [hp.factorization_self]; omega
    rw [hp.factorization, Finsupp.single_eq_of_ne (Ne.symm hq),zero_add]
    exact (Nat.factorization_le_iff_dvd hpos.ne' ht.ne').mpr hdv q
  rw [ha,contribution,← add_sum_erase _ _ hmem,add_sub_cancel_right]

theorem records {a : ℕ → ℤ} (hu : Unbounded (support a)) (r : ℕ) (hr : 0 < r) :
    ∃ R : Record a, r < R.P := by
  have hex : ∃ d : ℕ, 0 < d ∧ a d ≠ 0 ∧ ¬ d ∣ Nat.lcmUpto r := by
    obtain ⟨d,hd,hs⟩ := hu (Nat.lcmUpto r)
    exact ⟨d,by omega,hs,fun h => (not_le_of_gt hd) (Nat.le_of_dvd (Nat.lcmUpto_pos r) h)⟩
  let t := Nat.find hex
  obtain ⟨ht,hn,hnd⟩ : 0 < t ∧ a t ≠ 0 ∧ ¬ t ∣ Nat.lcmUpto r := Nat.find_spec hex
  have hem : t.primeFactors.Nonempty := by
    by_contra h
    exact hnd (divides_lcm ht hr (fun p hp => (h ⟨p,hp⟩).elim))
  obtain ⟨p,hp,hP⟩ := t.primeFactors.exists_mem_eq_sup hem (fun q => q^t.factorization q)
  obtain ⟨hp',hpt,_⟩ := Nat.mem_primeFactors.mp hp
  have hx (q) (hq : q ∈ t.primeFactors) : q^t.factorization q ≤ p^t.factorization p := by
    rw [← hP]; exact le_sup (f := fun q => q^t.factorization q) hq
  have hl : r < p^t.factorization p :=
    lt_of_not_ge fun h => hnd (divides_lcm ht hr (fun q hq => (hx q hq).trans h))
  have hdiv := divides_lcm ht (hr.trans hl) hx
  have hlog := (log_le_log (by positivity : 0 < (t:ℝ))
    (show (t:ℝ) ≤ Nat.lcmUpto (p^t.factorization p) by
      exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos _) hdiv)).trans (log_lcm _)
  refine ⟨⟨t,p,ht,hn,hp',hpt,hlog,one_step ht hp' hpt hr hl ?_⟩,hl⟩
  exact fun d hd hlt hn => by_contra fun h => Nat.find_min hex hlt ⟨hd,hn,h⟩

end PowerClasses
