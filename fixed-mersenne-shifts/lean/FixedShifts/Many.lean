module
public import FixedShifts.Reserve
public import FixedShifts.PoolSize

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open PrimeWords.Screen CoprimeSums.Sieve Finset

variable {s h X W L : ℕ} {P : ℕ → Finset ℕ}

structure Groups (s : ℕ) (P : ℕ → Finset ℕ) : Prop where
  size : ∀ k, 0 < k → #(P k) ≤ s
  small : ∀ k, 0 < k → ∀ x ∈ P k, x ≤ 2*s*k

structure Modulus (s W : ℕ) : Prop where
  pos : 0 < W
  smooth : ∀ p : ℕ, p.Prime → p ∣ W → p ≤ 2*s

def penalty (W x : ℕ) := if x = 0 then W else 1

def amount (W X x t : ℕ) :=
  if x ≤ X^4 then #(t+x).divisors / penalty W x else 0

def cap (L k : ℕ) := L+k+1+(8*allowance L k+3)

def rate (L k : ℕ) := 70*L+100*k+660

theorem px_bound {k x : ℕ} (hl : s ≤ 2^L) (hx : x ≤ 2*s*k) :
    x ≤ 2^(L+k+1) := by
  have hk : k ≤ 2^k := Nat.lt_two_pow_self.le
  exact hx.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) hk).trans_eq
    (by rw [pow_succ,pow_add]; ring))

theorem amount_average (hs : 1 ≤ s) (hl : s ≤ 2^L) (lo : span s h ≤ X)
    (hi : X ≤ (span s h)^8) (gp : Groups s P) (mw : Modulus s W) (hwx : 2*W ≤ X)
    {k x : ℕ} (hk : 0 < k) (hx : x ∈ P k) :
    ∑ t ∈ pool s h X W P, (amount W X x t:ℝ) ≤
      (#(pool s h X W P):ℝ) * 2^cap L k := by
  by_cases hxx : x ≤ X^4
  case neg =>
    simp only [amount, ite_eq_right hxx,Nat.cast_zero,sum_const_zero]
    positivity
  let Q := pool s h X W P
  let z := penalty W x * 2^(L+k+1)
  have wp := mw.pos
  have pos : 0 < penalty W x := by unfold penalty; split <;> omega
  have hxz : x ≤ z := (px_bound hl (gp.small k hk x hx)).trans
    (Nat.le_mul_of_pos_left _ pos)
  have h0 : x = 0 → W ≤ z := by
    intro hz
    unfold z penalty
    rw [ite_eq_left hz]
    exact Nat.le_mul_of_pos_right W (by positivity)
  have hmain (t : ℕ) (ht : t ∈ Q) :
      t+x ≤ (2*X^2)^2 ∧ (t+x).primeFactors ⊆ options 1 X s h k := by
    have ht' : t < X^4 := mem_range.mp (mem_filter.mp ht).1
    have hu : t+x ≤ (2*X^2)^2 := by nlinarith
    exact ⟨hu,translate_primes ht hk hx hs mw.smooth (gp.small k hk x hx) hu⟩
  have avg := div_mean (screened_at hs lo gp.size) wp hwx (site_free h W) h0 hxz
    hmain (fun _ hp => (mem_filter.mp hp).2.1) (prime_mass 1 h k hl hs hi)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < penalty W x by positivity)
  calc
    _ ≤ ∑ t ∈ Q, (#(t+x).divisors:ℝ) := by
      rw [sum_mul]
      refine sum_le_sum fun t _ => ?_
      simp only [amount,ite_eq_left hxx]
      exact_mod_cast Nat.div_mul_le_self #(t+x).divisors (penalty W x)
    _ ≤ _ := avg.trans_eq (by
      unfold z cap pool
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add 2 (L+k+1)]
      ring)

theorem count_bound {t x k : ℕ} (hl : s ≤ 2^L) (hx : x ≤ 2*s*k) (mw : Modulus s W)
    (ht : t < X^4) (he : k ≤ X^4 → amount W X x t ≤ 2^(cap L k + L + k + 2)) :
    #(t+x).divisors ≤ penalty W x * 2^rate L k := by
  have wp := mw.pos
  have pos : 0 < penalty W x := by unfold penalty; split <;> omega
  by_cases hz : k ≤ X^4 ∧ x ≤ X^4
  · have hh := he hz.1
    rw [amount,ite_eq_left hz.2] at hh
    have ha := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le hh)
    rw [mul_comm]
    refine ha.le.trans (Nat.mul_le_mul_right _ ?_)
    have hu : cap L k + L + k + 2 + 1 ≤ rate L k := by unfold cap allowance rate; omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hu)
    rw [pow_succ 2 (cap L k + L + k + 2)]
    have : 0 < 2^(cap L k + L + k + 2) := by positivity
    omega
  have le := px_bound hl hx
  have lk : k ≤ 2^(L+k+1) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Nat.card_divisors_le_self _).trans (le_trans ?_ (Nat.le_mul_of_pos_left _ pos))
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide)
    (show L+k+1+1 ≤ rate L k by unfold rate; omega))
  rw [pow_succ]
  omega

theorem many (hs : 1 ≤ s) (hl : s ≤ 2^L) (lo : span s h ≤ X)
    (hi : 2*X ≤ (span s h)^8) (gp : Groups s P) (mw : Modulus s W) (hwx : W ≤ X) :
    ∃ D ⊆ pool s h (2*X) W P, (2*X)^4 ≤ 4 * #D * W * 2^loss s h ∧
      ∀ t ∈ D, X^4 ≤ t ∧ ∀ k, 0 < k → ∀ x ∈ P k,
        #(t+x).divisors ≤ penalty W x * 2^rate L k := by
  have lo' : span s h ≤ 2*X := by omega
  let Q := pool s h (2*X) W P
  let R := pool s h X W P
  obtain ⟨D,hd,hc,hf⟩ := select (Q:=Q) P ((2*X)^4) L
    (fun _ => amount W (2*X)) (cap L) (fun k hk => (gp.size k hk).trans hl)
    (fun _ hk _ _ hx => amount_average hs hl lo' hi gp mw (by omega) hk hx)
  refine ⟨D \ R,sdiff_subset.trans hd,?_,?_⟩
  · have ha : 4 * #R ≤ #Q := pool_small hs lo gp.size mw.pos hwx
    rw [card_sdiff_of_subset hd] at hc
    have hb := card_le_card hd
    have hr := card_le_card (show R ∩ D ⊆ R from inter_subset_left)
    have hu : 2 * #Q ≤ 4 * #(D \ R) := by
      rw [card_sdiff]
      omega
    exact (pool_size hs lo' gp.size mw.pos (by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu))
  intro t ht
  obtain ⟨he,hn⟩ := mem_sdiff.mp ht
  have hq := hd he
  refine ⟨le_of_not_gt (fun hh => hn (mem_filter.mpr
    ⟨mem_range.mpr hh,(mem_filter.mp hq).2⟩)), fun k hk x hx => ?_⟩
  exact count_bound hl (gp.small k hk x hx) mw (mem_range.mp (mem_filter.mp hq).1)
    (fun hh => hf t he k hk hh x hx)

end FixedShifts.Screen
