module

public import LambertVariation.Exchange

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence.Layout
open Finset Real Sieve
open scoped Classical

variable {a N K H Z i k j : ℕ} (U : Layout a N K H Z)

theorem known_early (i : ℕ) (hj : j ∈ Icc 1 K) :
    U.known i j = U.hub.h j*U.train.m j*U.tab.total i j := by
  rw [known,Train.step,ite_eq_left hj]

theorem known_divides (i : ℕ) (hj : j ∈ Icc 1 K) : U.known i j ∣ U.root := by
  have hh := U.high
  have := (mem_Icc.mp hj).2
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (U.hub.divides (by omega : j ≤ H))
    (U.train.steps j)) (U.tab.root i j)

theorem count_known (i : ℕ) (hj : j ∈ Icc 1 K) :
    (U.known i j).divisors.card ≤ (U.F.divisors.card*2^N)*(U.train.m j).divisors.card := by
  rw [U.known_early i hj,mul_right_comm]
  refine (count_mul ..).trans (Nat.mul_le_mul_right _ ((count_mul ..).trans (Nat.mul_le_mul ?_ ?_)))
  · have hh := U.high
    have := (mem_Icc.mp hj).2
    exact card_le_card (Nat.divisors_subset_of_dvd (wheel_pos ..).ne' (U.hub.divides (by omega : j ≤ H)))
  have hs : U.tab.group i j ⊆ U.tab.rows := filter_subset ..
  exact (prod_cost (I:=U.tab.group i j) (fun k hk => U.tab.cost k (hs hk))).trans
    (Nat.pow_le_pow_right (by decide) ((card_le_card hs).trans U.few))

theorem remove_pair (hi : i ∈ U.tab.rows) (hk : k ∈ U.tab.rows) (hne : i ≠ k)
    (he : U.tab.s i j = U.tab.s k j) :
    ∃ l, U.tab.total i j = U.tab.p i*(U.tab.p k*l) ∧ l ∣ U.tab.size ∧
      (U.tab.p i).Coprime l ∧ (U.tab.p k).Coprime l := by
  let I := U.tab.group i j
  have hi' : i ∈ I := mem_filter.mpr ⟨hi,rfl⟩
  have hk' : k ∈ I.erase i := mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨hk,he.symm⟩⟩
  let J := (I.erase i).erase k
  have sub : J ⊆ U.tab.rows := (erase_subset ..).trans ((erase_subset ..).trans (filter_subset ..))
  refine ⟨∏ l ∈ J, U.tab.p l,?_,prod_dvd_prod_of_subset _ _ _ sub,
    Nat.coprime_prod_right_iff.mpr ?_,Nat.coprime_prod_right_iff.mpr ?_⟩
  · change (∏ l ∈ I, U.tab.p l) = _
    rw [← mul_prod_erase _ _ hi',← mul_prod_erase _ _ hk']
  · exact fun m hm => U.tab.pair i hi m (sub hm) (mem_erase.mp (mem_erase.mp hm).2).1.symm
  · exact fun m hm => U.tab.pair k hk m (sub hm) (mem_erase.mp hm).1.symm

theorem factors (hi : i ∈ U.tab.rows) (hk : k ∈ U.tab.rows) (hne : i ≠ k)
    (hj : j ∈ Icc 1 K) (he : U.tab.s i j = U.tab.s k j) :
    ∃ e, U.known i j = U.tab.p i*(U.tab.p k*(e*U.train.m j)) ∧
      (U.tab.p i).Coprime (e*U.train.m j) ∧ (U.tab.p k).Coprime (e*U.train.m j) ∧
      e.Coprime (U.train.m j) := by
  obtain ⟨l,hl,hd,h₁,h₂⟩ := U.remove_pair hi hk hne he
  have hh := U.high
  have := (mem_Icc.mp hj).2
  have hw := U.hub.divides (by omega : j ≤ H)
  have hm := U.train.part hj
  have h := U.lc.symm.of_dvd_right (Nat.mul_dvd_mul hw hm)
  refine ⟨U.hub.h j*l,?_,?_,?_,?_⟩
  · rw [U.known_early _ hj,hl];ring
  · rw [mul_right_comm]
    exact (h.of_dvd_left (U.tab.part hi)).mul_right h₁
  · rw [mul_right_comm]
    exact (h.of_dvd_left (U.tab.part hk)).mul_right h₂
  · exact ((U.wc.of_dvd_left hw).of_dvd_right hm).mul_left
      ((h.of_dvd_left hd).of_dvd_right (dvd_mul_left ..))

end LambertVariation.Congruence.Layout
