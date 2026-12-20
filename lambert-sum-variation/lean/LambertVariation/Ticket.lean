module

public import LambertVariation.Correlation

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

def hits {I J : Type} (f : J → (I → ℕ) → ℕ) (i : J) (p : ℕ) : Test I :=
  fun x => event p (f i x)

def joint {I J : Type} (w : Weight) (f : J → (I → ℕ) → ℕ) (s : Finset J) :=
  ∏ i ∈ s, (fun x => w (f i x) : Test I)

def coeff (m : ℕ) := exp (load m*16)*2^m*(2*exp 32)^m

theorem coeff_pos (m : ℕ) : 0 < coeff m := by unfold coeff; positivity

structure Ticket (m : ℕ) (S : Finset ℕ) (B ε E : ℝ) where
  w : Weight
  x : ℝ
  pos : 0 < x
  major : ∀ n, allow plain S n ≤ w n
  near : |x-vol plain S| ≤ ε*vol plain S
  charge : ∀ {I J : Type} [Fintype I] {f : J → (I → ℕ) → ℕ} {s : Finset J},
    Channel (hits f) s S → ∀ i ∈ s, Charge (modulus S) (fun x => w (f i x)) B
  estimate : ∀ {I J : Type} [Fintype I] {f : J → (I → ℕ) → ℕ} {s : Finset J},
    Channel (hits f) s S → s.card ≤ m →
    |mean (modulus S) (joint w f s) - x^s.card| ≤ E*x^s.card

variable {S T : Finset ℕ} {m k : ℕ} {B C ε δ E F : ℝ}

theorem Ticket.relax (H : Ticket m S B ε E) (hs : Fit plain S) (hb : B ≤ C)
    (he : ε ≤ δ) (hd : E ≤ F) :
    Nonempty (Ticket m S C δ F) := by
  exact ⟨⟨H.w,H.x,H.pos,H.major,
    H.near.trans (mul_le_mul_of_nonneg_right he hs.vol_pos.le),
    fun h i hi => (H.charge h i hi).raise hb,
    fun h hm => (H.estimate h hm).trans (mul_le_mul_of_nonneg_right hd (pow_nonneg H.pos.le _))⟩⟩

theorem Ticket.join (H : Ticket m S B ε E) (G : Ticket m T C δ F)
    (hs : Fit plain S) (ht : Fit plain T) (hd : Disjoint S T)
    (he : 0 ≤ ε) (hδ : δ ≤ 1) (hE : 0 ≤ E) (hF : F ≤ 1) :
    Nonempty (Ticket m (S ∪ T) (B*C) (2*ε+δ) (2*E+F)) := by
  have hv : vol plain (S ∪ T) = vol plain S*vol plain T := prod_union hd
  have hm : modulus (S ∪ T) = modulus S * modulus T := prod_union hd
  refine ⟨⟨H.w*G.w,H.x*G.x,mul_pos H.pos G.pos,?_,?_,?_,?_⟩⟩
  · intro n
    rw [allow_mul]
    exact mul_le_mul (H.major n) (G.major n) (mark_nn _) ((mark_nn _).trans (H.major n))
  · rw [hv]
    exact rel_mul hs.vol_pos.le ht.vol_pos.le he hδ H.near G.near
  · intro I J inst f s h i hi
    rw [hm]
    exact ((H.charge (h.sub subset_union_left) i hi).lift (dvd_mul_right ..)).mul
      ((G.charge (h.sub subset_union_right) i hi).lift (dvd_mul_left ..))
  · intro I J inst f s h hk
    have h1 := h.sub (subset_union_left (s₁:=S) (s₂:=T))
    have h2 := h.sub (subset_union_right (s₁:=S) (s₂:=T))
    have hh : joint (H.w*G.w) f s = joint H.w f s * joint G.w f s := by
      ext x
      simp only [joint,eval_prod,Pi.mul_apply,prod_mul_distrib]
    have hx := modulus_pos hs
    have hy := modulus_pos ht
    rw [hm,hh,joint,joint,independent hx hy (coprime_mod hs ht hd)
      (Charge.prod (H.charge h1)).period (Charge.prod (G.charge h2)).period
      (dvd_refl _) (Nat.mul_pos hx hy),mul_pow]
    exact rel_mul (pow_nonneg H.pos.le _) (pow_nonneg G.pos.le _) hE hF
      (H.estimate h1 hk) (G.estimate h2 hk)

theorem price_bound {t : ℝ} (h : Legal plain S 1 t) (ht : log 2 ≤ t) :
    price S ≤ exp (3*t) := by
  have hp (p) (hh : p ∈ S) : (p:ℝ) ≤ exp t :=
    (log_le_iff_le_exp (by exact_mod_cast (h.fit.primes _ hh).pos : 0 < (p:ℝ))).mp (h.size p hh)
  have hi : S ⊆ Icc 1 ⌊exp t⌋₊ := fun p hh =>
    mem_Icc.mpr ⟨(h.fit.primes _ hh).one_le,Nat.le_floor (hp p hh)⟩
  have ha : (S.card:ℝ) ≤ exp t := by
    have hf := card_le_card hi
    rw [Nat.card_Icc] at hf
    exact (show (S.card:ℝ) ≤ ⌊exp t⌋₊ by exact_mod_cast (show S.card ≤ ⌊exp t⌋₊ by omega)).trans
      (Nat.floor_le (exp_pos _).le)
  have hs : ∑ p ∈ S, (p:ℝ) ≤ exp t * exp t := by
    refine (sum_le_sum hp).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ha (exp_pos _).le
  have hx := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp ht
  rw [show 3*t=t+(t+t) by ring,exp_add,exp_add,price]
  nlinarith only [mul_le_mul hx hx (by norm_num) (exp_pos _).le,hs,
    mul_le_mul_of_nonneg_right hx (mul_pos (exp_pos t) (exp_pos t)).le]

end LambertVariation.Mesh
