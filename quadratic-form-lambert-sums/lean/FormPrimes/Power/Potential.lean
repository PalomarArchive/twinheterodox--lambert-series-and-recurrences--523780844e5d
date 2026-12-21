module

public import FormPrimes.Power.Moments

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Potential
variable {ι : Type} {P S : Finset ℕ} {I : Finset ι} {w : ι → ℝ}
  {E : ι → Finset ℕ} {s K : ℕ} {B : ℝ}

def cost (I : Finset ι) (E : ι → Finset ℕ) (w : ι → ℝ) (B : ℝ) (S : Finset ℕ) :=
  ∑ i ∈ I, w i * B ^ (S ∩ E i).card

theorem increment (hB : 1 ≤ B) (hw : ∀ i ∈ I, 0 ≤ w i)
    (he : ∀ i ∈ I, (E i).card ≤ K) (P S : Finset ℕ) :
    ∑ p ∈ P \ S, (cost I E w B (insert p S) - cost I E w B S) ≤
      K * B * cost I E w B S := by
  have hb := zero_le_one.trans hB
  unfold cost
  simp only [← sum_sub_distrib]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i hi => ?_
  set a := w i * B ^ (S ∩ E i).card
  have ha := mul_nonneg (hw i hi) (pow_nonneg hb (S ∩ E i).card)
  refine le_trans (b:=∑ p ∈ P \ S, if p ∈ E i then B * a else 0) ?_ ?_
  · refine sum_le_sum fun p hp => ?_
    split_ifs with h
    · have hn : p ∉ S ∩ E i := fun h' => (mem_sdiff.mp hp).2 (mem_inter.mp h').1
      rw [show insert p S ∩ E i = insert p (S ∩ E i) by ext; simp [h],
          card_insert_of_notMem hn,pow_succ]
      exact sub_le_self _ ha |>.trans_eq (by unfold a; ring)
    rw [show insert p S ∩ E i = S ∩ E i by ext; simp; grind,sub_self]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
  have hk := (card_le_card (show (P \ S).filter (· ∈ E i) ⊆ E i from
    fun p hp => (mem_filter.mp hp).2)).trans (he i hi)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (mul_nonneg hb ha)

/-- Each step can be chosen with an increase of at most 1/(2(s+1)). -/
theorem choose (hB : 1 ≤ B) (hw : ∀ i ∈ I, 0 ≤ w i)
    (he : ∀ i ∈ I, (E i).card ≤ K)
    (h0 : ∑ i ∈ I, w i ≤ 1/2)
    (hP : (s:ℝ) + 2 * (s+1) * K * B < P.card) :
    ∃ S ⊆ P, S.card = s ∧ cost I E w B S < 1 := by
  have hb := zero_le_one.trans hB
  have hd : 0 < 2*((s:ℝ)+1) := by positivity
  have hsmall (n : ℕ) (hn : n ≤ s) : 1/2 + n / (2*((s:ℝ)+1)) < 1 := by
    have hx : (n:ℝ) ≤ s := by exact_mod_cast hn
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ hd]
    linarith
  suffices hh : ∀ n ≤ s, ∃ S ⊆ P, S.card = n ∧
      cost I E w B S ≤ 1/2 + n/(2*((s:ℝ)+1)) by
    obtain ⟨S,hs,hc,ha⟩ := hh s le_rfl
    exact ⟨S,hs,hc,ha.trans_lt (hsmall s le_rfl)⟩
  intro n hn
  induction n with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simpa [cost] using h0⟩
  | succ n ih =>
    obtain ⟨S,hs,hc,ha⟩ := ih (by omega)
    have ht := ha.trans_lt (hsmall n (by omega))
    have hp : ∃ p ∈ P \ S, cost I E w B (insert p S) - cost I E w B S ≤
        1 / (2*((s:ℝ)+1)) := by
      by_contra! h
      have hx := (sum_le_sum (fun p hp => (h p hp).le)).trans (increment hB hw he P S)
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hx
      have hy := (div_le_iff₀ hd).mp (hx.trans (mul_le_of_le_one_right (by positivity) ht.le))
      have hsum := card_sdiff_add_card_eq_card hs
      rw [hc] at hsum
      have hx' : ((P \ S).card:ℝ) + n = P.card := by exact_mod_cast hsum
      have hn' : (n:ℝ) ≤ s := by exact_mod_cast show n ≤ s by omega
      linarith
    obtain ⟨p,hp,hi⟩ := hp
    exact ⟨insert p S,insert_subset (mem_sdiff.mp hp).1 hs,by
      rw [card_insert_of_notMem (mem_sdiff.mp hp).2,hc],by
      rw [Nat.cast_succ,add_div]; linarith⟩

end Potential
end PowerClasses
