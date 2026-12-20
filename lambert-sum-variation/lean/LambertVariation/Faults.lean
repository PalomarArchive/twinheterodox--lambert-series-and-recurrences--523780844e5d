module

public import LambertVariation.Switches

@[expose] public section
noncomputable section
namespace LambertVariation.Ladder
open Finset Real Filter Congruence Walk
open scoped Classical

variable {L : Ladder} {i a N K H b w j : ℕ} {f : ℕ → ℤ}

structure Faults (L : Ladder) (i K w : ℕ) (f : ℕ → ℤ) where
  q : ℕ → ℕ
  h : ℕ → ℕ
  E : ℕ → Finset ℕ
  test : ∀ j ∈ Icc 1 K, Changes f (q j) (h j) (exp (L.total i)) (E j)
  small : ∀ j ∈ Icc 1 K, (q j:ℝ) ≤ exp (L.z i)
  step : ∀ j ∈ Icc 1 K, (h j:ℝ) ≤ exp (L.z i)
  mass : ∀ j ∈ Icc 1 K, ((E j).card:ℝ) ≤ 2*exp (L.z i)
  far : ∀ j ∈ Icc 1 K, Far w (q j)
  pair : ∀ j ∈ Icc 1 K, ∀ k ∈ Icc 1 K, j ≠ k → (q j).Coprime (q k)

def limit (a N K H : ℕ) := width a N (K+1) H + wheel a N (K+1) H

theorem pack_bound {u : ℕ → ℕ} {z : ℝ}
    (h : ∀ j ∈ Icc 1 K, (u j:ℝ) ≤ exp z) :
    ((∏ j ∈ Icc 1 K, u j:ℕ):ℝ) ≤ exp (K*z) := by
  rw [Nat.cast_prod,exp_nat_mul]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) h).trans_eq ?_
  simp [prod_const,Nat.card_Icc]

namespace Faults
variable (D : Faults L i K (limit a N K H) f)

theorem qpos (hj : j ∈ Icc 1 K) : 0 < D.q j := by
  rcases (D.test j hj).basic with he|hp
  · rw [he];decide
  exact hp.pos

theorem large (hj : j ∈ Icc 1 K) (e : ℕ) : Far (limit a N K H) (D.q j^e) :=
  fun p hp hd => D.far j hj p hp (hp.dvd_of_dvd_pow hd)

def train (b : ℕ) : Train K (width a N (K+1) H) where
  m j := D.q j^(b^j-1)
  pos _ hj := pow_pos (D.qpos hj) _
  far _ hj := (D.large hj _).mono (Nat.le_add_right _ _)
  pair _ hj _ hk hn := ((D.pair _ hj _ hk hn).pow_left _).pow_right _

theorem cop (b : ℕ) : (wheel a N (K+1) H).Coprime (D.train b).size :=
  Nat.coprime_prod_right_iff.mpr fun _ hj =>
    (D.large hj _).unit (wheel_pos ..) (Nat.le_add_left _ _)

def core (b : ℕ) := wheel a N (K+1) H * (D.train b).size
def modulus (b : ℕ) := (D.core b)^2 * ∏ j ∈ Icc 1 K, D.h j

theorem pos (b : ℕ) : 0 < D.core b := Nat.mul_pos (wheel_pos ..) (D.train b).positive

theorem positive (b : ℕ) : 0 < D.modulus b :=
  Nat.mul_pos (pow_pos (D.pos _) _) (prod_pos fun _ hj => (D.test _ hj).step)

theorem divides (b : ℕ) : (D.core b)^2 ∣ D.modulus b := dvd_mul_right _ _

theorem part (b : ℕ) : D.core b ∣ D.modulus b :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (D.divides b)

def charge (a N K H b : ℕ) : ℝ := 2*((wheel a N (K+1) H:ℝ) + K*(b:ℝ)^K)+K

theorem bound (hb : 2 ≤ b) :
    (D.modulus b:ℝ) ≤ exp (charge a N K H b*L.z i) := by
  have ht : ((D.train b).size:ℝ) ≤ exp (K*((b:ℝ)^K*L.z i)) := by
    apply pack_bound
    intro j hj
    have hm := Nat.pow_le_pow_right (by omega : 0 < b) (mem_Icc.mp hj).2
    have he : b^j-1 ≤ b^K := by omega
    change ((D.q j^(b^j-1):ℕ):ℝ) ≤ _
    rw [← Nat.cast_pow b K,exp_nat_mul,Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) (D.small j hj) _).trans
      (pow_le_pow_right₀ (one_le_exp_iff.mpr (by linarith [L.pos i])) he)
  have hw : (wheel a N (K+1) H:ℝ) ≤ exp (wheel a N (K+1) H * L.z i) := by
    exact (le_mul_of_one_le_right (by positivity) (L.pos i)).trans
      (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
  have hc := mul_le_mul hw ht (by positivity) (exp_pos _).le
  rw [← exp_add] at hc
  rw [modulus,core,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hc 2) (pack_bound D.step)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul,← exp_add]
  unfold charge
  push_cast
  ring_nf

end Faults
end LambertVariation.Ladder
