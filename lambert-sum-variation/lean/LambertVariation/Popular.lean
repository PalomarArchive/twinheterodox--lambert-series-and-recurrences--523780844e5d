module

public import LambertVariation.Many

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

variable {k R M P : ℕ} {S T : Finset ℕ} {V : ℝ}

theorem total_le (x : Fin k → Fin R) : total (point x) ≤ k*R := by
  have hh : (∑ _ : Fin k, R) = k*R := by simp
  exact (sum_le_sum (s:=univ) fun i _ => (x i).isLt.le).trans_eq hh

namespace Pattern
variable (A : Pattern k)

def ceiling := ∑ i, A.u i
def costAt (x : Fin k → ℕ) := ∑ i, A.u i * x i

theorem cost_le (x : Fin k → Fin R) : A.costAt (point x) ≤ A.ceiling*R := by
  rw [ceiling,sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (x i).isLt.le

theorem equation (c M z : ℕ) (i : Fin k) (x : Fin k → ℕ) :
    (A.form c M z i).value x = (c:ℤ)-M*(A.costAt x:ℤ)+
      (M:ℤ)*((total x:ℤ)-z)*A.u i := by
  simp only [Linear.value,form,intercept,coeffAt,costAt,total,Nat.cast_sum,Nat.cast_mul,
    mul_sub,sub_mul,sum_sub_distrib,← mul_sum]
  rw [mul_sum (s:=univ) (a:=(M:ℤ)) (f:=fun j => (A.u j:ℤ)*x j)]
  ring_nf

def target (P : ℕ) (V : ℝ) (M c : ℕ) : Test (Fin k) := fun x =>
  mark (((c:ℤ) - M*(A.costAt x:ℤ)).natAbs ∈ reservoir P V)

theorem treasure (x : Fin k → Fin R) (hP : 0 < P) (hM : M*(A.ceiling*R) ≤ P)
    (hT : ∀ p ∈ T, p ∣ M ∧ p.Prime ∧ (p:ℝ) ≤ V) :
    ((reservoir P V).card:ℝ) ≤ ∑ c ∈ admissible T P, A.target P V M c (point x) := by
  have hh : ((reservoir P V).card:ℝ) = ∑ _ ∈ reservoir P V, (1:ℝ) := by simp
  rw [hh]
  apply pack (fun p => p + M*A.costAt (point x))
  · intro p hp
    obtain ⟨hp',hv⟩ := mem_filter.mp hp
    have hp1 := Nat.le_of_mem_primesLE hp'
    have hp2 := Nat.prime_of_mem_primesLE hp'
    have hx := (Nat.mul_le_mul_left M (A.cost_le x)).trans hM
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro q hq hd
    obtain ⟨ha,hb,hc⟩ := hT q hq
    have he := (Nat.prime_dvd_prime_iff_eq hb hp2).mp
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left ha _)).mp hd)
    rw [he] at hc
    exact hv.not_ge hc
  · exact fun _ _ _ _ h => Nat.add_right_cancel h
  · intro p hp
    simp only [target,Nat.cast_add,Nat.cast_mul,add_sub_cancel_right,Int.natAbs_natCast]
    exact (mark_yes hp).ge
  · exact fun _ _ => mark_nn _

theorem popular (hr : 0 < R) (hP : 0 < P) (hM : M*(A.ceiling*R) ≤ P)
    (hT : ∀ p ∈ T, p ∣ M ∧ p.Prime ∧ (p:ℝ) ≤ V) {r : ℝ}
    (hd : ((admissible T P).card:ℝ)*(k+1)*r < (reservoir P V).card) :
    ∃ c ∈ admissible T P, ∃ z ∈ range ((k+1)*R),
      r < (R:ℝ)*mean R (onDiag z (A.target P V M c)) := by
  let : NeZero R := ⟨hr.ne'⟩
  let U := admissible T P
  let B := range ((k+1)*R)
  have hall (x : Fin k → Fin R) : ((reservoir P V).card:ℝ) ≤ ∑ c ∈ U, ∑ z ∈ B,
      onDiag z (A.target P V M c) (point x) := by
    refine (A.treasure x hP hM hT).trans ?_
    refine le_of_eq (sum_congr rfl fun c _ => ?_)
    have hx : total (point x) ∈ B := mem_range.mpr (by
      rw [add_mul,one_mul]
      exact lt_of_le_of_lt (total_le x) (by omega))
    rw [sum_eq_single_of_mem _ hx (fun i _ hi => by rw [onDiag,mark_no (Ne.symm hi),zero_mul]),onDiag,mark_yes rfl,one_mul]
  have hh : ((reservoir P V).card:ℝ) ≤ ∑ c ∈ U, ∑ z ∈ B,
      mean R (onDiag z (A.target P V M c)) := by
    simp_rw [mean_as,← expect_sum_comm]
    exact (expect_const univ_nonempty _).symm.le.trans (expect_le_expect fun x _ => hall x)
  by_contra! hb
  have he : (R:ℝ)*(∑ c ∈ U, ∑ z ∈ B, mean R (onDiag z (A.target P V M c))) ≤
      ∑ _c ∈ U, ∑ _z ∈ B, r := by
    rw [mul_sum]
    apply sum_le_sum
    intro c hc
    rw [mul_sum]
    exact sum_le_sum (hb c hc)
  have hf := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg R)).trans he
  simp only [B,U,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hf
  linarith only [hf,mul_lt_mul_of_pos_left hd (by positivity : (0:ℝ)<R)]

end Pattern
end LambertVariation.Mesh
