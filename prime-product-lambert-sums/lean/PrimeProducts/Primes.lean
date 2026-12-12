module

public import PrimeProducts.Select
public import Mathlib.NumberTheory.Bertrand

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

def rough (D n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → D < p

theorem fresh_primes (D M : ℕ) (hd : 0 < D) :
    ∃ r : ℕ, 0 < r ∧ r ≤ (D * 2^M)^M ∧ r.primeFactors.card = M ∧
      ∀ p : ℕ, p.Prime → p ∣ r → D < p ∧ p ≤ D * 2^M := by
  have aux (m : ℕ) : ∃ S : Finset ℕ, S.card = m ∧
      ∀ p ∈ S, Nat.Prime p ∧ D < p ∧ p ≤ D * 2^m := by
    induction m with
    | zero => exact ⟨∅,by simp⟩
    | succ m ih =>
      obtain ⟨S,hs,h⟩ := ih
      obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (D*2^m) (by positivity)
      have hn : p ∉ S := fun he => (not_lt.mpr (h p he).2.2) h₁
      refine ⟨insert p S,by rw [card_insert_of_notMem hn,hs],?_⟩
      rw [pow_succ,← mul_assoc,mul_comm _ 2]
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨hp,lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) h₁,h₂⟩
      obtain ⟨ha,hb,hc⟩ := h i hi
      exact ⟨ha,hb,by omega⟩
  obtain ⟨S,hs,h⟩ := aux M
  let r := ∏ p ∈ S, p
  have hr : 0 < r := prod_pos fun p hp => (h p hp).1.pos
  have he : r.primeFactors = S := Nat.primeFactors_prod fun p hp => (h p hp).1
  refine ⟨r,hr,?_,he ▸ hs,?_⟩
  · calc
      _ ≤ ∏ _p ∈ S, D * 2^M := prod_le_prod (fun p hp => (h p hp).2.2)
      _ = _ := by rw [prod_const,hs]
  intro p hp hpr
  exact (h p (he ▸ Nat.mem_primeFactors.mpr ⟨hp,hpr,hr.ne'⟩)).2

theorem prime_conflict {m n p : ℕ} (hc : m.Coprime n) (hp : p.Prime)
    (hm : p ∣ m) (hn : p ∣ n) : False :=
  hp.not_dvd_one (hc ▸ Nat.dvd_gcd hm hn : p ∣ 1)

theorem pool {ι : Type} (F : Finset ι) (D M : ℕ) (hd : 0 < D) :
    ∃ R : ι → ℕ, (F : Set ι).Pairwise (Function.onFun Nat.Coprime R) ∧
      ∀ i ∈ F, 0 < R i ∧ R i ≤ (D * 2^(F.card*M))^M ∧ (R i).primeFactors.card = M ∧
      ∀ p : ℕ, p.Prime → p ∣ R i → D < p ∧ p ≤ D * 2^(F.card*M) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert t F ht ih =>
    obtain ⟨R,hc,hr⟩ := ih
    let B := D * 2^(F.card*M)
    obtain ⟨r,hp,hb,he,h⟩ := fresh_primes B M (by unfold B; positivity)
    have hd' : D ≤ B := Nat.le_mul_of_pos_right _ (by positivity)
    have hB : B ≤ B*2^M := Nat.le_mul_of_pos_right _ (by positivity)
    have hh : ∀ i ∈ F, r.Coprime (R i) := by
      intro i hi
      apply Nat.coprime_of_dvd'
      intro p pp h₁ h₂
      exact ((not_lt.mpr ((hr i hi).2.2.2 p pp h₂).2) (h p pp h₁).1).elim
    refine ⟨fun i => if i = t then r else R i,?_,?_⟩
    · intro i hi j hj hij
      change Nat.Coprime (if i = t then r else R i) (if j = t then r else R j)
      split_ifs with h₁ h₂ h₃
      · exact (hij (h₁.trans h₂.symm)).elim
      · exact hh j ((mem_insert.mp hj).resolve_left h₂)
      · exact (hh i ((mem_insert.mp hi).resolve_left h₁)).symm
      exact hc ((mem_insert.mp hi).resolve_left h₁) ((mem_insert.mp hj).resolve_left h₃) hij
    rw [card_insert_of_notMem ht,Nat.succ_mul,pow_add,← mul_assoc]
    intro i hi
    dsimp only
    split_ifs with hi'
    · exact ⟨hp,hb,he,fun p pp hpr => ⟨hd'.trans_lt (h p pp hpr).1,(h p pp hpr).2⟩⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hr i ((mem_insert.mp hi).resolve_left hi')
    exact ⟨h₁,h₂.trans (Nat.pow_le_pow_left hB M),h₃,fun p pp hpr =>
      ⟨(h₄ p pp hpr).1,(h₄ p pp hpr).2.trans hB⟩⟩

end PrimeProducts
