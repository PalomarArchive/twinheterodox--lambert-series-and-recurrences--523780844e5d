module

public import FormPrimes.Power.AllTails

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Draws

variable {P : Finset ℕ} {k l p D : ℕ} {Z : ℝ}

def landed (P : Finset ℕ) (k : ℕ) (a : ZMod p) :=
  (univ : Finset (Draws P k)).filter fun v => (result v : ZMod p) = a

theorem shortened (hp : P ⊆ window Z) (hz : 1 < Z)
    (hl : l ≤ k) (hw : (2*Z)^l < (p:ℝ)) (hq : ∀ q ∈ P, q.Coprime p) (a : ZMod p) :
    (landed P k a).card ≤ P.card^(k-l)*l^l := by
  induction k, hl using Nat.le_induction generalizing a with
  | base =>
    rw [Nat.sub_self,pow_zero,one_mul]
    refine le_trans (card_le_card ?_) (collision (fun q hh => (inWindow (hp hh)).1) l a.val)
    intro v hv
    have he := (mem_filter.mp hv).2
    have ht : result v < p := by exact_mod_cast (limits hp hz v).2.trans_lt hw
    exact mem_filter.mpr ⟨mem_univ _,by rw [← he,ZMod.val_natCast_of_lt ht]⟩
  | succ k h ih =>
    let r (q : P) := landed P k (((q:ℕ):ZMod p)⁻¹*a)
    have ht : landed P (k+1) a ⊆ (univ : Finset P).biUnion
        (fun q => (r q).image (fun v => (Fin.cons q v : Draws P (k+1)))) := by
      intro v hv
      have he := (mem_filter.mp hv).2
      let q := v 0
      let w := fun i : Fin k => v i.succ
      have he' : result v = (q:ℕ)*result w := Fin.prod_univ_succ _
      refine mem_biUnion.mpr ⟨q,mem_univ _,mem_image.mpr ⟨w,?_,?_⟩⟩
      · refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [← he,he',Nat.cast_mul,← mul_assoc,ZMod.inv_mul_of_unit _
          ((ZMod.isUnit_iff_coprime _ _).mpr (hq _ q.property)),one_mul]
      · funext i
        cases i using Fin.cases <;> simp [q,w]
    refine (card_le_card ht).trans (card_biUnion_le.trans ?_)
    refine le_trans (sum_le_sum fun q _ =>
      (card_image_le.trans (ih (((q:ℕ):ZMod p)⁻¹*a)))) ?_
    rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,Nat.succ_sub h,pow_succ',mul_assoc]

theorem large_prime (hp : P ⊆ window Z) (hz : 1 < Z)
    (hl : l ≤ k) (hw : (2*Z)^l < (p:ℝ)) (hq : ∀ q ∈ P, q.Coprime p)
    (hD : 0 < D) (pp : p.Prime) (Y : RowPoly D) :
    ((univ : Finset (Draws P k)).filter (fun v => p ∣ Y.trimmed (result v))).card ≤
      2*D*(P.card^(k-l)*l^l) := by
  have ht : (univ : Finset (Draws P k)).filter (fun v => p ∣ Y.trimmed (result v)) ⊆
      (Y.roots p).biUnion (landed P k) := by
    intro v hv
    have hg : (result v).Coprime p := Nat.coprime_prod_left_iff.mpr fun i _ => hq _ (v i).property
    exact mem_biUnion.mpr ⟨_,Y.root pp hg (mem_filter.mp hv).2,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (card_le_card ht).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun a _ => shortened hp hz hl hw hq a).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Y.roots_card hD pp)

end Draws

end PowerClasses
