module

public import FormPrimes.Power.SecondaryChoice

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Lines Real

variable {P S : Finset ℕ} {m J E H k Q : ℕ} {Z F B : ℝ}

theorem Law.choose_v {ι : Type} {T : Finset ι} {y : ι → ℕ} (u : Law T y Q F B)
    (hs : S ⊆ window Z) (hc : ∀ p ∈ S, Nat.Coprime p Q)
    (hf : 2*Z ≤ F) (hz : 0 < Z) (hb : 0 ≤ B) (hm : m ≤ J) (hH : H < Z)
    (hy : ∀ v ∈ T, ∀ p ∈ S, Nat.Coprime (y v) p)
    (hcost : (S.card:ℝ) * cost J E H * B * 2 < √Z) :
    ∃ v ∈ T, ∀ p ∈ S, clearAt m J E H (y v) p := by
  let bad (p : ℕ) := T.filter fun v => ¬clearAt m J E H (y v) p
  have ht : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr u.nonempty
  have hh (p) (hp : p ∈ S) : ((bad p).card:ℝ) ≤ cost J E H * (B * (2/√Z) * T.card) := by
    obtain ⟨h1,h2,h3⟩ := inWindow (hs hp)
    exact u.lost E (hc p hp) (h3.trans hf) h1 hz h2 hb hm
      (by exact_mod_cast hH.trans_le h2) (fun v h => hy v h p hp)
  have hu : ((S.biUnion bad).card:ℝ) < T.card := by
    refine lt_of_le_of_lt (b:=∑ p ∈ S, ((bad p).card:ℝ)) (by
      exact_mod_cast (card_biUnion_le (s:=S) (t:=bad))) ?_
    refine lt_of_le_of_lt (sum_le_sum hh) ?_
    rw [sum_const,nsmul_eq_mul]
    have hx := mul_lt_mul_of_pos_right ((div_lt_one (by positivity : 0 < √Z)).mpr hcost) ht
    convert hx using 1 <;> ring
  by_contra! he
  have hsub : T ⊆ S.biUnion bad := by
    intro v hv
    obtain ⟨p,hp,h⟩ := he v hv
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hv,h⟩⟩
  exact hu.not_ge (Nat.cast_le.mpr (card_le_card hsub))

namespace Draws

theorem product (hp : P ⊆ window Z) (v : Draws P k) : PrimeProduct P (result v) := by
  refine ⟨prod_pos fun i _ => (inWindow (hp (v i).property)).1.pos,fun p h hd => ?_⟩
  obtain ⟨i,_,hi⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp h) (fun j => (v j:ℕ))).mp hd
  rw [(Nat.prime_dvd_prime_iff_eq h (inWindow (hp (v i).property)).1).mp hi]
  exact (v i).property

theorem avoids (hp : P ⊆ window Z) (v : Draws P k) {p : ℕ}
    (h : p.Prime) (he : p ∉ P) : Nat.Coprime (result v) p :=
  (h.coprime_iff_not_dvd.mpr (fun hd => he ((product hp v).2 p h hd))).symm

theorem limits (hp : P ⊆ window Z) (hz : 1 < Z) (v : Draws P k) :
    Z^k ≤ (result v:ℝ) ∧ (result v:ℝ) ≤ (2*Z)^k := by
  rw [result,Nat.cast_prod]
  have hz' := zero_lt_one.trans hz
  constructor
  · simpa using prod_le_prod₀ (s:=(univ:Finset (Fin k))) (f:=fun _ => Z)
      (g:=fun i => (v i:ℕ)) (fun _ _ => hz'.le)
      (fun i _ => (inWindow (hp (v i).property)).2.1)
  simpa using prod_le_prod₀ (s:=(univ:Finset (Fin k))) (g:=fun _ => 2*Z)
    (f:=fun i => ((v i:ℕ):ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => (inWindow (hp (v i).property)).2.2)

end Draws

end PowerClasses
