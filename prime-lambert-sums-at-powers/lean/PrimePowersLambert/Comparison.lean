module

public import PrimePowersLambert.Increment
public import PrimePowersLambert.Fourth

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def variance (P : Finset ℕ) (Z : ℕ → ℕ → ℝ) : ℝ := ∑ p ∈ P, moment p (Z p) 2

theorem comparison (R : ℕ) (P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (hR : 10 ≤ R)
    (hc : P.card ≤ R) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ R ∧ Good p (Z p)) :
    |mean (R^16) (total P Z)| ≤ P.card * (1/(1000000*(R:ℝ))) ∧
    |moment (R^16) (total P Z) 2 - variance P Z| ≤ 3*P.card*(1/(1000000*(R:ℝ))) ∧
    moment (R^16) (total P Z) 4 ≤
      3*(variance P Z)^2 + 5/1000 * variance P Z + 15*P.card*(1/(1000000*(R:ℝ))) := by
  have hlim : ∀ S : Finset ℕ, S.card ≤ R →
      (S.card : ℝ) * (1/(1000000*(R:ℝ))) ≤ 1/1000000 := by
    intro S hS
    have he : (S.card:ℝ) ≤ R := by exact_mod_cast hS
    have hh : 0 < R := by omega
    field_simp
    linarith
  induction P using Finset.induction_on with
  | empty => simp [variance,total,mean,moment]
  | @insert p Q hp ih =>
    have hc' : Q.card ≤ R := (card_le_card (subset_insert ..)).trans hc
    have hh : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ R ∧ Good q (Z q) :=
      fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨h₁,h₂,h₃⟩ := ih hc' hh
    obtain ⟨hp',hl,hf⟩ := hP p (mem_insert_self ..)
    have hstep := increment (R^16) p (Z p) (total Q Z) (1/(1000000*(R:ℝ)))
      (pow_pos (by omega) _) hf (h₁.trans (hlim Q hc'))
      (fun u k hk => mixed R p Q Z (Z p) hR hp'.pos hl hf hc' (fun q hq =>
        ⟨(Nat.coprime_primes hp' (hh q hq).1).mpr (by rintro rfl; contradiction),
          (hh q hq).2⟩) u k hk)
    have ht : total (insert p Q) Z = fun i => Z p i + total Q Z i := by
      funext i; simp only [total,sum_insert hp]
    have hv : variance (insert p Q) Z = moment p (Z p) 2 + variance Q Z := sum_insert hp
    rw [ht,hv,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,mean_add]
    obtain ⟨h₄,h₅,h₆⟩ := hstep
    refine ⟨(abs_add_le ..).trans (by linarith),?_,?_⟩
    · rw [abs_le] at h₂ h₅ ⊢
      constructor <;> linarith
    · have hl' : moment (R^16) (total Q Z) 2 ≤ variance Q Z + 3/1000000 := by
        linarith [(abs_le.mp h₂).2,hlim Q hc']
      have hpos := (single p _ hf).1
      nlinarith [mul_le_mul_of_nonneg_right hl' hpos]

theorem separation (R : ℕ) (P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (hR : 10 ≤ R)
    (hc : P.card ≤ R) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ R ∧ Good p (Z p))
    (hl : 1/12 ≤ variance P Z) (hu : variance P Z ≤ 1/12+1/1000)
    (c : ℝ) (z : ℕ → ℤ) :
    1/100 ≤ mean (R^16) (fun i => |total P Z i - c - z i|) := by
  obtain ⟨h₁,h₂,h₃⟩ := comparison R P Z hR hc hP
  have hlim : (P.card:ℝ) * (1/(1000000*(R:ℝ))) ≤ 1/1000000 := by
    have he : (P.card:ℝ) ≤ R := by exact_mod_cast hc
    have hh : 0 < R := by omega
    field_simp;linarith
  rw [abs_le] at h₂
  apply distinguish _ (pow_pos (by omega) _) _ _ _ _ _ c z
  · linarith
  · linarith
  · linarith
  · linarith [pow_le_pow_left₀ (by linarith) hu 2]

end PrimePowersLambert
