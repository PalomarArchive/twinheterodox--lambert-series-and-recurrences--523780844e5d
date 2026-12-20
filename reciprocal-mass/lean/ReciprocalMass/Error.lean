module

public import ReciprocalMass.Coordinates

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real
open scoped Classical

def err (L R M a : ℕ) (f : Weight) := test R M a f - (R:ℝ)/M * avg L f

variable {L R M a K P : ℕ} {f g : Weight}

theorem err_add (f g : Weight) : err L R M a (f+g) = err L R M a f + err L R M a g := by
  simp only [err,test,avg,Pi.add_apply,mul_add,sum_add_distrib,add_div]
  ring

theorem err_sub (f g : Weight) : err L R M a (f-g) = err L R M a f - err L R M a g := by
  simp only [err,test,avg_sub,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

theorem err_sum (S : Finset ℕ) (u : ℕ → Weight) :
    err L R M a (fun n => ∑ i ∈ S, u i n) = ∑ i ∈ S, err L R M a (u i) := by
  simp only [err,test,avg_sum,mul_sum,sum_sub_distrib]
  rw [sum_comm]

theorem err_mask (r : ℕ) (h : Period K f) (hL : 0 < L) (hk : K ∣ L)
    (hp : P ∣ L) (hc : P.Coprime K) (hm : M.Coprime P) :
    err L R M a (mask P r f) = err L R (M*P) (Nat.chineseRemainder hm a r).val f := by
  rw [err,err,test_mask _ _ hm,independent _ h hL hk hp hc,Nat.cast_mul]
  ring

theorem err_trivial (a R : ℕ) (hm : 0 < M) (hl : 0 < L) (h : Unit f) :
    |err L R M a f| ≤ (R:ℝ)/M + 1 := by
  have h₁ := test_mono R M a (f := 0) (g := f) fun n => (h n).1
  have h₂ := (test_mono R M a (f := f) (g := 1) fun n => (h n).2).trans
    (ap_bounds R a hm).2.le
  rw [show test R M a 0 = 0 by simp [test]] at h₁
  have hv := avg_unit hl h
  have hr : 0 ≤ (R:ℝ)/M := by positivity
  rw [err,abs_le]
  constructor
  · linarith [mul_le_of_le_one_right hr hv.2]
  · linarith [mul_nonneg hr hv.1]

theorem err_constant (a R : ℕ) (hm : 0 < M) (hl : 0 < L) {x : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) : |err L R M a (fun _ => x)| ≤ 1 := by
  have he : test R M a (fun _ => x) = test R M a 1 * x := by simp [test,sum_mul]
  rw [err,avg_const hl,he,← sub_mul,abs_mul,abs_of_nonneg hx.1]
  refine (mul_le_of_le_one_left hx.1 ?_).trans hx.2
  obtain ⟨h₁,h₂⟩ := ap_bounds R a hm
  rw [abs_le]
  constructor <;> linarith

namespace Table
variable {D : Table} {S : Finset ℕ} {p : ℕ} {y : ℝ}

theorem err_step (h : D.observes (insert p S) f) (hl : D.legal (insert p S) L y)
    (hL : 0 < L) (hc : (D.m p).Coprime (D.period S)) (hm : M.Coprime (D.m p)) :
    err L R M a f = err L R M a (fixedAt hc 0 f) + ∑ r ∈ D.hits p,
      (err L R (M*D.m p) (Nat.chineseRemainder hm a r).val (fixedAt hc r f) -
       err L R (M*D.m p) (Nat.chineseRemainder hm a r).val (fixedAt hc 0 f)) := by
  let u : ℕ → Weight := fun r => mask (D.m p) r (fixedAt hc r f) - mask (D.m p) r (fixedAt hc 0 f)
  have he : f = fixedAt hc 0 f + fun n => ∑ r ∈ D.hits p, u r n :=
    funext (decompose h hl hc)
  have hp := (dvd_prod_of_mem D.m (mem_insert_self p S)).trans hl.1
  have he' (r s : ℕ) := err_mask (R := R) (a := a) r
    (fixedAt_observes (hc := hc) h s).periodic hL hl.restrict.1 hp hc hm
  conv => lhs; rw [he,err_add,err_sum _ u]
  simp only [u,err_sub,he']

end Table
end ReciprocalMass.Sieve
