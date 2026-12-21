module

public import FormPrimes.Power.BigErrors

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


open Real

variable {e t K a n b M : ℕ} {E : Finset ℕ}

theorem divides_factorial_power (hn : 0 < n) (hs : n < 2^b)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ K) : n ∣ K.factorial^b := by
  induction b generalizing n with
  | zero => rw [pow_zero] at hs;omega
  | succ b ih =>
    by_cases hu : n = 1
    · rw [hu];exact one_dvd _
    obtain ⟨p,pp,hd⟩ := Nat.exists_prime_and_dvd hu
    have hh := Nat.dvd_factorial pp.pos (hp p pp hd)
    obtain ⟨m,rfl⟩ := hd
    rw [pow_succ'] at hs ⊢
    refine mul_dvd_mul hh (ih (Nat.pos_of_mul_pos_left hn) ?_ (fun q pq hq =>
      hp q pq (hq.trans (dvd_mul_left ..))))
    exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp
      ((Nat.mul_le_mul_right m pp.two_le).trans_lt hs)

def ResidualCover (E : Finset ℕ) (t M a K : ℕ) :=
  ∀ e ∈ E, errorPart e t < a →
    (∀ p : ℕ, p.Prime → p ∣ errorPart e t → p ≤ K) → e ∣ M

theorem cover_by_part {s : ℕ} (hs : errorPart e t ∣ s) : e ∣ t*s := by
  have h := mul_dvd_mul (Nat.gcd_dvd_right e t) hs
  rwa [errorPart,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at h

theorem factorial_cover (he : ∀ e ∈ E, 0 < e) (ha : a ≤ 2^b) :
    ResidualCover E t (t*K.factorial^b) a K := fun e h hm hp =>
  cover_by_part (divides_factorial_power (errorPart_pos (he e h) _) (hm.trans_le ha) hp)

def reserve (E : Finset ℕ) (t a : ℕ) :=
  ∏ e ∈ E, if errorPart e t < a then errorPart e t else 1

theorem reserve_cover : ResidualCover E t (t*reserve E t a) a K := by
  intro e h hm _
  apply cover_by_part
  have hd := dvd_prod_of_mem (fun d => if errorPart d t < a then errorPart d t else 1) h
  simpa only [ite_eq_left hm,reserve] using hd

theorem reserve_size (he : ∀ e ∈ E, 0 < e) (ha : 1 ≤ a) :
    0 < reserve E t a ∧ reserve E t a ≤ a^E.card := by
  unfold reserve
  refine ⟨prod_pos (fun e h => ?_),?_⟩
  · split
    · exact errorPart_pos (he _ h) _
    · decide
  exact le_trans (prod_le_prod (g:=fun _ => a) (fun e _ => by split <;> omega))
    (by rw [prod_const])

theorem ResidualCover.lift (h : ResidualCover E t M a K) {M' : ℕ} (hd : M ∣ M') :
    ResidualCover E t M' a K := fun e he ha hp => (h e he ha hp).trans hd

end PowerClasses
