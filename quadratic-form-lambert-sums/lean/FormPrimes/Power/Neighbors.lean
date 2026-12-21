module

public import FormPrimes.Power.Powers
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace PowerClasses.Lines
open Finset Polynomial
open scoped Classical

variable {p j i e j' i' e' J B H m D : ℕ}

def conflict (p j i e j' i' e' : ℕ) : (ZMod p)[X] :=
  C ((j:ZMod p)-i)*X^e' + C ((j':ZMod p)-j)*X^(e+e') + C ((i':ZMod p)-j')*X^e

theorem sep (hi : i < p) (hj : j < p) (hne : i ≠ j) : (i:ZMod p)-j ≠ 0 :=
  sub_ne_zero.mpr fun h => hne (((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt hi hj)

theorem distinct (hi : i < p) (hj : j < p) (hi' : i' < p) (hj' : j' < p)
    (hne : i ≠ j) (he : 0 < e) (h : e' ≠ e ∨ j' ≠ j ∨ i' ≠ i) :
    conflict p j i e j' i' e' ≠ 0 := by
  intro hz
  by_cases h1 : e' = e
  · subst e'
    by_cases h2 : j' = j
    · subst j'
      have hc := congrArg (fun q : (ZMod p)[X] => q.coeff e) hz
      simp only [conflict,coeff_add,coeff_C_mul_X_pow,ite_true,sub_self,ite_self,
        add_zero,coeff_zero] at hc
      apply sep hi' hi (by tauto)
      linear_combination hc
    have hc := congrArg (fun q : (ZMod p)[X] => q.coeff (e+e)) hz
    simp only [conflict,coeff_add,coeff_C_mul_X_pow,ite_true,
      ite_eq_right (show e+e ≠ e by omega),zero_add,add_zero,coeff_zero] at hc
    exact sep hj' hj h2 hc
  have hc := congrArg (fun q : (ZMod p)[X] => q.coeff e') hz
  simp only [conflict,coeff_add,coeff_C_mul_X_pow,ite_true,ite_eq_right h1,
    ite_eq_right (show e' ≠ e+e' by omega),add_zero,coeff_zero] at hc
  exact sep hj hi hne.symm hc

variable [Fact p.Prime]

def forbidden (p j i e J B H : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (range (J+1)).biUnion fun j' => (range (B+1)).biUnion fun e' =>
    (range (H+1)).biUnion fun i' => (conflict p j i e j' i' e').roots.toFinset

def cost (J B H : ℕ) := (J+1)*((B+1)*((H+1)*(B+B)))

theorem loss (he : e ≤ B) : (forbidden p j i e J B H).card ≤ cost J B H := by
  unfold forbidden cost
  conv_rhs => rw [← card_range (J+1),← card_range (B+1),← card_range (H+1)]
  apply card_biUnion_le_card_mul
  intro j' _
  apply card_biUnion_le_card_mul
  intro e' he'
  apply card_biUnion_le_card_mul
  intro i' _
  have h1 := Nat.lt_succ_iff.mp (mem_range.mp he')
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  unfold conflict
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_X_pow_le ..).trans (by omega)
    exact (natDegree_C_mul_X_pow_le ..).trans (by omega)
  exact (natDegree_C_mul_X_pow_le ..).trans (by omega)

def place (z v : ZMod p) (m j i e : ℕ) : ZMod p :=
  v^e*(z+(j:ZMod p)-m) + i - j

theorem avoids {v z : ZMod p} (hv : v ∉ forbidden p j i e J B H)
    (hJ : J < p) (hH : H < p) (hj : j ≤ J) (hi : i ≤ H) (hne : i ≠ j) (he : 0 < e)
    (hz : place z v m j i e = 0) (hj' : j' ≤ J) (hi' : i' ≤ H) (he' : e' ≤ B)
    (hd : e' ≠ e ∨ j' ≠ j ∨ i' ≠ i) : place z v m j' i' e' ≠ 0 := by
  intro hh
  apply hv
  have h1 := distinct (hi.trans_lt hH) (hj.trans_lt hJ) (hi'.trans_lt hH)
    (hj'.trans_lt hJ) hne he hd
  refine mem_biUnion.mpr ⟨j',mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨e',mem_range.mpr (by omega),mem_biUnion.mpr ⟨i',mem_range.mpr (by omega),?_⟩⟩⟩
  rw [Multiset.mem_toFinset,mem_roots h1,IsRoot.def]
  simp only [conflict,eval_add,eval_mul,eval_C,eval_pow,eval_X,pow_add]
  unfold place at hz hh
  linear_combination v^e * hh - v^e' * hz

def expense (D J B H : ℕ) := 4*(2*(D*B))^4*(cost J B H+1)

theorem local_choice {a : ZMod p} (ha : a ≠ 0) (hD : 0 < D) (hJ : J < p)
    (hH : H < p) (hj : j ≤ J) (hm : m ≤ J) (hi : i ≤ H) (hne : i ≠ j) (hd : j ≠ m)
    (he : 0 < e) (hb : e ≤ B) (hp : expense D J B H < p) :
    ∃ u v : ZMod p, u ≠ 0 ∧ v ≠ 0 ∧ place (a*u^D) v m j i e = 0 ∧
      ∀ j' i' e', j' ≤ J → i' ≤ H → e' ≤ B → (e' ≠ e ∨ j' ≠ j ∨ i' ≠ i) →
        place (a*u^D) v m j' i' e' ≠ 0 := by
  have h1 := sep (hj.trans_lt hJ) (hi.trans_lt hH) hne.symm
  have h2 := sep (hj.trans_lt hJ) (hm.trans_lt hJ) hd
  obtain ⟨u,v,hu,hv,hx,hy⟩ := curve (div_ne_zero ha h1) (div_ne_zero h2 h1) hD he
    (forbidden p j i e J B H) (by
      rw [ZMod.card]
      apply lt_of_le_of_lt _ hp
      unfold expense
      gcongr
      exact loss hb)
  have hz : place (a*u^D) v m j i e = 0 := by
    unfold place
    field_simp at hy
    linear_combination hy
  exact ⟨u,v,hu,hv,hz,fun _ _ _ => avoids hx hJ hH hj hi hne he hz⟩

end PowerClasses.Lines
