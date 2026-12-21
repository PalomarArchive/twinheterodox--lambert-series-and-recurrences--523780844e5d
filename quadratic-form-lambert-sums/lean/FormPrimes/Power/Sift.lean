module

public import FormPrimes.Power.Overlay

@[expose] public section
noncomputable section
namespace PowerClasses.Modular
open Finset Real
open scoped Classical

/-- Logarithmic cutoff t. At each recursion the cutoff is divided by four,
while the permitted number of residue classes doubles. -/
structure Legal (A : Rules) (S : Finset ℕ) (m : ℕ) (t : ℝ) : Prop where
  fit : Fit A S
  size : ∀ p ∈ S, log p ≤ t
  balance : ∀ p ∈ S, ((A p).card:ℝ)^2 * log p ≤ (m:ℝ)^2*t

variable {A : Rules} {S T : Finset ℕ} {t : ℝ} {m : ℕ}

theorem Legal.sub (h : Legal A S m t) (hs : T ⊆ S) : Legal A T m t :=
  ⟨h.fit.sub hs,fun p hp => h.size p (hs hp),fun p hp => h.balance p (hs hp)⟩

theorem Legal.next (h : Legal A S m t) :
    Legal A (S.filter fun p => log p ≤ t/4) (2*m) (t/4) := by
  refine ⟨h.fit.sub (filter_subset ..),fun p hp => (mem_filter.mp hp).2,?_⟩
  intro p hp
  refine (h.balance p (mem_filter.mp hp).1).trans_eq ?_
  push_cast; ring

theorem Fit.floor (h : Fit A S) : exp (-2 * mass A S) ≤ vol A S := by
  rw [mass,mul_sum,exp_sum]
  apply prod_le_prod₀ (fun _ _ => (exp_pos _).le)
  intro p hp
  have h1 := h.rate_le hp
  have h2 := rate_nn A p
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h3 := mul_le_mul_of_nonneg_right (add_one_le_exp (2*rate A p))
    (show 0 ≤ 1-rate A p by linarith)
  nlinarith

theorem bulk_le (A : Rules) (S : Finset ℕ) : bulk A S ≤ exp (2*mass A S) := by
  rw [mass,mul_sum,exp_sum]
  exact prod_le_prod₀ (fun p _ => by linarith [rate_nn A p])
    fun p _ => by rw [add_comm]; exact add_one_le_exp _

theorem relative_band {W : ℝ} (hw : 1 ≤ W) (hs : ∀ p ∈ S, (p:ℝ) ≤ W)
    (h : Fit A S) {k : ℕ} (hk : 16*mass A S ≤ k) :
    Works A S (W^k) (exp (-(k:ℝ)/4)*vol A S) := by
  obtain ⟨G,hg⟩ := approximate h hw hs
  obtain ⟨D⟩ := hg k
  refine ⟨G,?_⟩
  apply D.relax le_rfl
  have half : (1/2:ℝ) ≤ exp (-1/2) := by
    rw [show (-1:ℝ)/2= -(1/2) by ring,exp_neg,le_inv_comm₀ (by norm_num) (by positivity)]
    have := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  refine (mul_le_mul (bulk_le A S) (pow_le_pow_left₀ (by norm_num) half k)
    (by positivity) (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.floor (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith

theorem Legal.mass_le (h : Legal A S m t) (ht : 0 < t)
    (hs : ∀ p ∈ S, t/4 < log p) : mass A S ≤ 64*m := by
  have h1 := Sieve.prime_band ht (fun p hp => ⟨h.fit.primes p hp,hs p hp,h.size p hp⟩)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*(m:ℝ) by positivity)
  rw [mul_sum] at h2
  refine le_trans (sum_le_sum ?_) (h2.trans_eq (by ring))
  intro p hp
  have hc : ((A p).card:ℝ) ≤ 2*m := by
    have ha := (mul_le_mul_of_nonneg_left (hs p hp).le
      (sq_nonneg ((A p).card:ℝ))).trans (h.balance p hp)
    have hb : ((A p).card:ℝ)^2 ≤ (2*(m:ℝ))^2 := by
      apply (mul_le_mul_iff_left₀ ht).mp
      nlinarith only [ha]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [rate,← mul_div_assoc,mul_one]
  have hφ : (p.totient:ℝ) = p - 1 := by
    rw [Nat.totient_prime (h.fit.primes p hp),Nat.cast_sub (h.fit.primes p hp).pos];simp
  have ht' : (2:ℝ) ≤ p := by exact_mod_cast (h.fit.primes _ hp).two_le
  rw [hφ,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) p)]

theorem Legal.layer (h : Legal A S m t) (ht : log 2 ≤ t)
    (hs : ∀ p ∈ S, t/4 < log p) :
    Works A S (exp (1536*m*t)) (exp (-16*m)*vol A S) := by
  have ht' : 0 < t := by linarith [Sieve.log_two_lower]
  have hp (p) (hh : p ∈ S) : (p:ℝ) ≤ exp t :=
    (log_le_iff_le_exp (by exact_mod_cast (h.fit.primes _ hh).pos)).mp (h.size p hh)
  obtain ⟨F,⟨H⟩⟩ := relative_band (one_le_exp_iff.mpr ht'.le) hp h.fit (k:=1536*m) (by
    push_cast;linarith [h.mass_le ht' hs])
  refine ⟨F,?_⟩
  apply H.relax
  · rw [← exp_nat_mul,exp_le_exp]
    push_cast;exact le_rfl
  · apply mul_le_mul_of_nonneg_right _ h.fit.vol_pos.le
    rw [exp_le_exp]
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem stratified_aux (k : ℕ) (h : Legal A S m t) (hm : 0 < m)
    (ht : 1/8 ≤ t) (hk : 4*t ≤ k) :
    mass A S ≤ 256*m*√t - 64*m ∧
    Works A S (exp (4096*m*t)) (exp (-8*m)*vol A S) := by
  induction k generalizing S t m with
  | zero => simp only [Nat.cast_zero] at hk; linarith
  | succ k ih =>
    by_cases ht' : log 2 ≤ t
    · have ht0 := Sieve.log_two_lower.trans ht'
      let T := S.filter fun p : ℕ => log p ≤ t/4
      let U := S.filter fun p : ℕ => ¬log p ≤ t/4
      have hh : U ∪ T = S := by rw [union_comm]; exact filter_union_filter_not_eq ..
      have hd : Disjoint U T := disjoint_left.mpr fun _ hu ht => (mem_filter.mp hu).2 (mem_filter.mp ht).2
      have hu : Legal A U m t := h.sub (filter_subset ..)
      have hs : ∀ p ∈ U, t/4 < log p := fun _ hp => lt_of_not_ge (mem_filter.mp hp).2
      have hm2 : 0 < 2*m := by positivity
      obtain ⟨ha,_,⟨H⟩⟩ := ih h.next hm2 (by linarith) (by push_cast at hk;linarith)
      obtain ⟨_,⟨G⟩⟩ := hu.layer ht' hs
      constructor
      · rw [← hh,mass,sum_union hd]
        have hb := hu.mass_le (by linarith) hs
        rw [sqrt_div (by linarith),show √(4:ℝ) = 2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]] at ha
        push_cast at ha
        unfold mass at hb ha
        linarith
      · rw [← hh]
        obtain ⟨E,⟨F⟩⟩ := G.combine H hd hu.fit h.next.fit (exp_pos _).le (exp_pos _).le
          (exp_pos _).le (exp_pos _).le ((Sieve.exp_small hm2).trans (by norm_num))
        refine ⟨E,?_⟩
        apply F.relax (Sieve.combined_cost hm ht0)
        rw [hh]
        exact mul_le_mul_of_nonneg_right (Sieve.combined_loss hm) h.fit.vol_pos.le
    · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
        ht' ((log_le_log (by norm_num : (0:ℝ)<2)
          (by exact_mod_cast (h.fit.primes _ hp).two_le : (2:ℝ) ≤ p)).trans (h.size p hp))
      subst S
      have ht0 : 0 < t := by linarith
      constructor
      · simp only [mass,sum_empty]
        have hs : 1/4 ≤ √t := (le_sqrt (by norm_num) ht0.le).mpr (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) m)]
      · exact ⟨bare A,blank A (one_le_exp_iff.mpr (by positivity)) (by simp [vol];positivity)⟩

theorem stratified (h : Legal A S 1 t) (ht : 1 ≤ t) :
    exp (-512 * √t) ≤ vol A S ∧
    Works A S (exp (4096*t)) (vol A S / 16) := by
  obtain ⟨ha,E,⟨H⟩⟩ := stratified_aux _ h (by decide) (by linarith) (Nat.le_ceil (4*t))
  have hs := Sieve.exp_small (by decide : 0 < 1)
  simp only [Nat.cast_one,mul_one] at ha hs H
  exact ⟨(exp_le_exp.mpr (by linarith)).trans h.fit.floor,
    E,H.relax le_rfl ((mul_le_mul_of_nonneg_right hs h.fit.vol_pos.le).trans_eq (by ring))⟩

end PowerClasses.Modular
