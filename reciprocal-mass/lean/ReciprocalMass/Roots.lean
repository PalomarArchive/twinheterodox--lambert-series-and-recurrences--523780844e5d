module

public import ReciprocalMass.Transfer

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real
open scoped Classical

variable {p J Y L M : ℕ} {S : Finset ℕ}

def Complete (L Y : ℕ) := 0 < L ∧ ∀ d, 0 < d → d ≤ Y → d ∣ L

def indices (J Y : ℕ) (S : Finset ℕ) :=
  ∀ p ∈ S, Nat.Prime p ∧ J < p ∧ p ≤ Y

def Hit (J p n : ℕ) := ∃ j ∈ Icc 1 J, p ∣ n+j

def modulus (Y p : ℕ) := p ^ Nat.log p Y

def roots (J Y : ℕ) : Table :=
  ⟨modulus Y,fun p => (range (modulus Y p)).filter (Hit J p)⟩

theorem dvd_modulus (hp : p.Prime) (hy : p ≤ Y) : p ∣ modulus Y p :=
  dvd_pow_self p (ne_of_gt (Nat.log_pos hp.one_lt hy))

theorem modulus_pos (Y : ℕ) (hp : p.Prime) : 0 < modulus Y p := pow_pos hp.pos _

theorem no_hit (h : J < p) : ¬ Hit J p 0 := by
  rintro ⟨j,hj,hp⟩
  rw [zero_add] at hp
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact not_le_of_gt h ((Nat.le_of_dvd h₁ hp).trans h₂)

theorem period_divides (h : indices J Y S) (hc : Complete L Y) :
    (roots J Y).period S ∣ L := by
  induction S using Finset.induction_on with
  | empty => simp [Table.period]
  | @insert p S hp ih =>
    obtain ⟨hp',_,hy⟩ := h p (mem_insert_self ..)
    have hg : (modulus Y p).Coprime ((roots J Y).period S) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact ((Nat.coprime_primes hp' (h q (mem_insert_of_mem hq)).1).mpr
        (fun he => hp (he.symm ▸ hq))).pow _ _
    rw [Table.period,prod_insert hp]
    exact hg.mul_dvd_of_dvd_of_dvd (hc.2 _ (modulus_pos _ hp')
      (Nat.pow_log_le_self _ (hp'.pos.trans_le hy).ne')) (ih fun q hq => h q (mem_insert_of_mem hq))

theorem roots_legal (hi : indices J Y S) (hc : Complete L Y) :
    (roots J Y).legal S L Y := by
  refine ⟨period_divides hi hc,?_,?_⟩
  · intro p hp q hq hn
    exact ((Nat.coprime_primes (hi _ hp).1 (hi _ hq).1).mpr hn).pow _ _
  intro p hp
  obtain ⟨hp',hj,hy⟩ := hi _ hp
  refine ⟨modulus_pos _ hp',?_,fun he => no_hit hj (mem_filter.mp he).2,filter_subset ..⟩
  change (modulus Y p:ℝ) ≤ Y
  exact_mod_cast Nat.pow_log_le_self p (hp'.pos.trans_le hy).ne'

theorem period_coprime (J Y : ℕ) (hs : ∀ p ∈ S, M.Coprime p) :
    M.Coprime ((roots J Y).period S) :=
  Nat.coprime_prod_right_iff.mpr fun p hp => (hs p hp).pow_right _

theorem hit_bound {K : ℕ} {f : Weight} (J : ℕ) (hf : ∀ n, 0 ≤ f n)
    (h : Period K f) (hL : 0 < L) (hk : K ∣ L) (hm : p ∣ L) (hc : p.Coprime K) :
    avg L (fun n => mark (Hit J p n) * f n) ≤ J * (avg L f / p) := by
  let u (j : ℕ) : Weight := fun n => mark (p ∣ n+j) * f n
  have hu (j : ℕ) : avg L (u j) = avg L f / p := independent_shift h hL hk hm hc
  have hx : avg L (fun n => ∑ j ∈ Icc 1 J, u j n) = J * (avg L f / p) := by
    simp [avg_sum,hu]
  rw [← hx]
  apply avg_mono
  intro n
  have hn (j : ℕ) (_ : j ∈ Icc 1 J) : 0 ≤ u j n := mul_nonneg (mark_nn _) (hf n)
  by_cases hh : Hit J p n
  · rw [mark_yes hh,one_mul]
    obtain ⟨j,hj,hd⟩ := hh
    exact le_trans (by simp [u,hd]) (single_le_sum hn hj)
  rw [mark_no hh,zero_mul]
  exact sum_nonneg hn

theorem roots_card (J : ℕ) (hp : p.Prime) (hy : p ≤ Y) :
    ((roots J Y).hits p).card / (modulus Y p:ℝ) ≤ (J:ℝ) / p := by
  have hm := modulus_pos Y hp
  have hx := hit_bound J (f := fun _ => 1) (fun _ => zero_le_one)
    (K := 1) (fun _ _ _ => rfl) hm (one_dvd _) (dvd_modulus hp hy) (Nat.coprime_one_right _)
  rw [avg_const hm,avg] at hx
  simpa only [mul_one,count_mark,roots,mul_one_div] using hx

end ReciprocalMass.Sieve
