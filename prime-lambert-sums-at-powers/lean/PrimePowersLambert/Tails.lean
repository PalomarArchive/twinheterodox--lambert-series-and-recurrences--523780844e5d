module

public import PrimePowersLambert.Window

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def free (U : ℕ) (c : ℕ → ℕ → ℤ) (m k : ℕ) : ℤ :=
  ∑ p ∈ m.primeFactors with ¬p ∣ U, c p k

theorem factor_count (n : ℕ) : n.primeFactors.card ≤ n := by
  by_cases h : n=0
  · simp [h]
  exact (Nat.lt_two_pow_self (n := n.primeFactors.card)).le.trans (SparseLambert.count n (by omega))

theorem linear_bound (D : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (S : Finset ℕ) (k : ℕ) :
    |∑ p ∈ S, (c p k:ℝ)| ≤ S.card * J := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_sum (s := S) (fun p _ => hc.2.2.1 p k)

theorem tail_converges (D : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    Summable (fun i : ℕ => (digit c (n+(i+1)):ℝ)*r^(i+1)) := by
  have h₁ := ((summable_geometric_of_lt_one hr.le hr').mul_left (n:ℝ)).add
    (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rwa [Real.norm_eq_abs,abs_of_pos hr] : ‖r‖ < 1)).summable
  apply Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr (h₁.mul_left J))
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hr _),digit,Int.cast_sum]
  simp only [← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_comm J,← Nat.cast_add]
  exact (linear_bound _ _ _ hc _ _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast factor_count _) hc.2.1.le)

theorem translated (D b : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r < 1) (hbr : (b:ℝ)*r = 1)
    (n : ℕ) : whole ((b:ℝ)^n * tail r c 0 - tail r c n) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    have ht : (b:ℝ)*tail r c n = digit c (n+1) + tail r c (n+1) := by
      rw [tail,(tail_converges _ _ _ _ hc hr hr' n).tsum_eq_zero_add,mul_add,
        ← tsum_mul_left,tail]
      simp only [zero_add,pow_one]
      congr 1
      · rw [mul_left_comm,hbr,mul_one]
      apply tsum_congr;intro i
      rw [show n+(i+1+1)=n+1+(i+1) by omega,pow_succ' r (i+1),mul_left_comm,← mul_assoc (b:ℝ) r,
        hbr,one_mul]
    obtain ⟨z,hz⟩ := ih
    use b*z+digit c (n+1)
    push_cast;rw [← hz,pow_succ']
    linarith

theorem propagate (D b : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r < 1) (hbr : (b:ℝ)*r = 1) (h : whole (tail r c 0))
    (n : ℕ) : whole (tail r c n) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := translated D b r J c hc hr hr' hbr n
  refine ⟨(b:ℤ)^n*x-y,?_⟩
  push_cast;rw [← hx,← hy];ring

theorem free_digit (D U m q k : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ)
    (hc : Regular D J c) (hu : 0 < U) (hd : D ∣ m) (hq : q ∣ U) (hk : 0 < k) :
    digit c (m+k) = free U c (q*(m+k)) k +
      ∑ p ∈ U.primeFactors, if p ∣ m+k then c p k else 0 := by
  have hq' : q ≠ 0 := fun h => by rw [h,zero_dvd_iff] at hq;omega
  have hm : m+k ≠ 0 := by omega
  have he : ∀ p, c p (m+k) = c p k := fun p => hc.2.2.2 p _ _
    (by simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right k)
  unfold digit free
  simp_rw [he]
  rw [← sum_filter_add_sum_filter_not _ (fun p => ¬p ∣ U),← sum_filter]
  congr 1
  · congr 1
    ext p
    simp only [mem_filter,Nat.primeFactors_mul hq' hm,mem_union]
    exact ⟨fun h => ⟨.inr h.1,h.2⟩,fun h => ⟨h.1.resolve_left (fun hp =>
      h.2 ((Nat.dvd_of_mem_primeFactors hp).trans hq)),h.2⟩⟩
  congr 1
  ext p
  simp [Nat.mem_primeFactors,hk.ne',hu.ne',and_comm,and_left_comm]

end PrimePowersLambert
