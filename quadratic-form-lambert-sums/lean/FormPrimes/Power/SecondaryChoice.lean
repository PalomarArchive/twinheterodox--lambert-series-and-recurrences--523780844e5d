module

public import FormPrimes.Power.Concentration

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Lines Real

def clearAt (m J E H v p : ℕ) : Prop :=
  ∀ j e i, j ≤ J → e ≤ E → J < i → i ≤ H → ¬(p:ℤ) ∣ location 0 v m j i e

variable {m J E H v p j e i : ℕ} {Z : ℝ}

open Polynomial in
theorem clear_root [Fact p.Prime] (hm : m ≤ J) (hH : H < p)
    (hj : j ≤ J) (he : e ≤ E) (hi : J < i) (hi' : i ≤ H)
    (hd : (p:ℤ) ∣ location 0 v m j i e) :
    (v:ZMod p) ∈ forbidden p m m 0 J E H := by
    have hn : conflict p m m 0 j i e ≠ 0 := by
      intro h
      have ht := congrArg (Polynomial.eval (0:ZMod p)) h
      by_cases he : e = 0
      · simp [conflict,he] at ht
        apply sep (hi'.trans_lt hH) (show m < p by omega) (show i ≠ m by omega)
        linear_combination ht
      simp [conflict,he] at ht
      exact sep (hi'.trans_lt hH) (show j < p by omega) (show i ≠ j by omega) ht
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨e,mem_range.mpr (by omega),mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),?_⟩⟩⟩
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot.def]
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    simp [conflict,location] at ht ⊢
    linear_combination ht

theorem prime_factor_cost (hp : p.Prime) (hz : 0 < Z) (hzp : Z ≤ p) :
    (p:ℝ)^(1/4:ℝ) / p.totient ≤ 2 / √Z := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht : (p.totient:ℝ) = p - 1 := by rw [Nat.totient_prime hp,Nat.cast_sub hp.pos]; simp
  have hh : (p:ℝ)^(1/4:ℝ) ≤ √p := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [ht,div_le_div_iff₀ (by linarith) (by positivity)]
  have hl := mul_le_mul hh (sqrt_le_sqrt hzp) (sqrt_nonneg _) (sqrt_nonneg _)
  rw [mul_self_sqrt (Nat.cast_nonneg _)] at hl
  linarith

namespace Law
variable {ι : Type} {T : Finset ι} {y : ι → ℕ} {Q : ℕ} {F B : ℝ} (u : Law T y Q F B)
include u

theorem lost (E : ℕ) (hc : p.Coprime Q) (hf : (p:ℝ) ≤ F)
    (hp : p.Prime) (hz : 0 < Z) (hzp : Z ≤ p) (hb : 0 ≤ B)
    (hm : m ≤ J) (hH : H < p) (hy : ∀ v ∈ T, Nat.Coprime (y v) p) :
    ((T.filter fun v => ¬clearAt m J E H (y v) p).card:ℝ) ≤
      cost J E H * (B * (2/√Z) * T.card) := by
  have : Fact p.Prime := ⟨hp⟩
  let R := (forbidden p m m 0 J E H).filter IsUnit
  have ht : (T.filter fun v => ¬clearAt m J E H (y v) p) ⊆ T.filter fun v =>
      (y v:ZMod p) ∈ R := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_filter.mp hv
    unfold clearAt at h2
    push Not at h2
    obtain ⟨j,e,i,hj,he,hi,hi',hd⟩ := h2
    exact mem_filter.mpr ⟨h1,mem_filter.mpr ⟨clear_root hm hH hj he hi hi' hd,
      (ZMod.isUnit_iff_coprime _ _).mpr (hy v h1)⟩⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card ht))
    ((u.classes hc hf R (fun a h => (mem_filter.mp h).2)).trans ?_)
  have hr : R.card ≤ cost J E H := (card_filter_le ..).trans (loss (Nat.zero_le _))
  rw [mul_div_assoc B]
  have ha := prime_factor_cost hp hz hzp
  gcongr

end Law

end PowerClasses
