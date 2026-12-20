module

public import ReciprocalMass.Avoid

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real
open scoped Classical

variable {J Y p n v L : ℕ} {E : Rules} {S U : Finset ℕ}

def Safe (J Y : ℕ) (S : Finset ℕ) := indices J Y S ∧ ∀ p ∈ S, 2*J ≤ p

def bill (J : ℕ) (S : Finset ℕ) := (2:ℝ)*J * ∑ p ∈ S, 1/(p:ℝ)

def V (L : ℕ) (E : Rules) := avg L (avoid E)

theorem V_nn (L : ℕ) (E : Rules) : 0 ≤ V L E :=
  div_nonneg (sum_nonneg fun _ _ => mark_nn _) (by positivity)

theorem V_empty (hl : 0 < L) : V L ∅ = 1 := by
  rw [V,show avoid ∅ = fun _ => 1 from funext fun _ => mark_yes (by simp [Avoid]),avg_const hl]

theorem bill_nn (J : ℕ) (U : Finset ℕ) : 0 ≤ bill J U := by unfold bill; positivity

theorem bill_mono (J : ℕ) (h : U ⊆ S) : bill J U ≤ bill J S :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h (by intros; positivity))
    (by positivity)

theorem charge_loss {x a b : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ x) (hx : x ≤ 1/2) (h : a-x*a ≤ b) :
    a ≤ exp (2*x) * b := by
  have h' : a ≤ (2*x+1)*(a-x*a) := by
    nlinarith [mul_nonneg (show 0 ≤ x*(1-2*x) by nlinarith [sq_nonneg x]) ha]
  exact h'.trans (mul_le_mul (add_one_le_exp _) h (by nlinarith) (exp_pos _).le)

theorem Safe.sub (h : Safe J Y S) (ht : U ⊆ S) : Safe J Y U :=
  ⟨fun q hq => h.1 q (ht hq),fun q hq => h.2 q (ht hq)⟩

theorem add_prime (h : Fits J Y E S) (hl : Complete L Y) (hs : Safe J Y S)
    (hu : U ⊆ S) (hp : p ∈ S) (hne : p ∉ U) :
    V L (keep E U) ≤ exp (2*((J:ℝ)/p)) * V L (keep E (insert p U)) := by
  obtain ⟨hp',_,hy⟩ := hs.1 p hp
  have hc : ∀ q ∈ U, p.Coprime q := fun q hq =>
    (Nat.coprime_primes hp' (hs.1 q (hu hq)).1).mpr (fun he => hne (he.symm ▸ hq))
  have h₀ := hit_bound J (f := avoid (keep E U)) (fun n => (avoid_unit _ n).1)
    (h.keep U).observes.periodic hl.1 (period_divides (hs.sub hu).1 hl)
    (hl.2 _ hp'.pos hy) (period_coprime _ _ hc)
  have hm := avg_mono L (f := avoid (keep E U) -
      fun n => mark (Hit J p n) * avoid (keep E U) n) (keep_loss h U p)
  rw [avg_sub] at hm
  refine charge_loss (V_nn ..) (by positivity) ?_ ?_
  · rw [div_le_div_iff₀ (by exact_mod_cast hp'.pos) (by norm_num),one_mul,mul_comm]
    exact_mod_cast hs.2 p hp
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact (sub_le_sub_left h₀ _).trans hm

theorem restore (h : Fits J Y E S) (hl : Complete L Y) (hs : Safe J Y S)
    (hu : U ⊆ S) :
    V L (keep E (S \ U)) ≤ exp (bill J U) * V L E := by
  induction U using Finset.induction_on with
  | empty => simp [h.full,bill]
  | @insert p U hp ih =>
    have hp' := hu (mem_insert_self ..)
    have he : insert p (S \ insert p U) = S \ U := by
      ext q
      by_cases hq : q = p
      · subst q; simp [hp,hp']
      simp [hq]
    have hx := add_prime h hl hs (U := S \ insert p U) sdiff_subset hp' (by simp)
    rw [he] at hx
    have hb : bill J (insert p U) = 2*((J:ℝ)/p) + bill J U := by
      rw [bill,bill,sum_insert hp]
      ring
    rw [hb,exp_add,mul_assoc]
    exact hx.trans (mul_le_mul_of_nonneg_left (ih fun q hq => hu (mem_insert_of_mem hq))
      (exp_pos _).le)

def skip (E : Rules) (S : Finset ℕ) (v : ℕ) := keep E (S \ v.primeFactors)

theorem skip_le (h : Fits J Y E S) (hl : Complete L Y) (hs : Safe J Y S) (v : ℕ) :
    V L (skip E S v) ≤ exp (bill J (S ∩ v.primeFactors)) * V L E := by
  have he : S \ (S ∩ v.primeFactors) = S \ v.primeFactors := by ext; simp
  simpa only [skip,he] using restore h hl hs (U := S ∩ v.primeFactors) inter_subset_left

end ReciprocalMass.Sieve
