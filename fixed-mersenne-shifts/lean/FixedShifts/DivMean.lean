module
public import FixedShifts.RatioDiv

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open PrimeWords.Screen CoprimeSums.Sieve Finset

theorem short_divisors {n Y : ℕ} (hn : 0 < n) (hy : n ≤ Y^2) :
    #n.divisors ≤ 2 * #(n.divisors.filter (· ≤ Y)) := by
  have hl : #(n.divisors.filter (fun d => ¬d ≤ Y)) ≤
      #(n.divisors.filter (· ≤ Y)) := by
    apply card_le_card_of_injOn (fun d => n/d)
    · intro d hd
      obtain ⟨ha,hg⟩ := mem_filter.mp hd
      have hv := (Nat.mem_divisors.mp ha).1
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv,hn.ne'⟩,?_⟩
      by_contra hb
      have lt := Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge hb) (lt_of_not_ge hg)
      rw [Nat.div_mul_cancel hv,← sq] at lt
      exact lt.not_ge hy
    intro d hd e he heq
    dsimp only at heq
    have back (a : ℕ) (ha : a ∈ n.divisors) : n/(n/a) = a :=
      Nat.div_div_self (Nat.mem_divisors.mp ha).1 hn.ne'
    exact (back d (mem_filter.mp hd).1).symm.trans
      ((congrArg (fun x => n/x) heq).trans (back e (mem_filter.mp he).1))
  have hu := card_filter_add_card_filter_not (s:=n.divisors) (· ≤ Y)
  omega

theorem point_div {n Y : ℕ} {J : Finset ℕ} (hc : n.primeFactors ⊆ J)
    (hy : n ≤ Y^2) :
    (#n.divisors:ℝ) ≤ 2 * ∑ d ∈ supported Y J, if d ∣ n then (1:ℝ) else 0 := by
  by_cases hz : n = 0
  · simp [hz]
  have hn := Nat.pos_of_ne_zero hz
  rw [sum_boole]
  norm_cast
  refine (short_divisors hn hy).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro d hd
  obtain ⟨ha,hh⟩ := mem_filter.mp hd
  have dv := (Nat.mem_divisors.mp ha).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv hn,hh⟩,
    (Nat.primeFactors_mono dv hn.ne').trans hc⟩,dv⟩

variable {S : Finset ℕ} {B : ℕ → Finset ℕ} {X W x : ℕ}

theorem div_mean (plan : Plan B S X) (hW : 0 < W) (hw : 2*W ≤ X) (hf : Free S W)
    {z : ℕ} (hx : x = 0 → W ≤ z) (hxz : x ≤ z) {J : Finset ℕ} (h : ∀ t ∈ Pool B S X W 0,
       t+x ≤ (2*X^2)^2 ∧ (t+x).primeFactors ⊆ J)
    (hj : ∀ p ∈ J, p.Prime) {A : ℕ} (mass : ∑ p ∈ J, (1:ℝ)/p ≤ A) :
    ∑ t ∈ Pool B S X W 0, (#(t+x).divisors:ℝ) ≤
    ↑(#(Pool B S X W 0)) * z * 2^(8*A+3) := by
  let Q := Pool B S X W 0
  let U := supported (2*X^2) J
  calc
    _ ≤ ∑ t ∈ Q, 2 * ∑ d ∈ U, if d ∣ t+x then (1:ℝ) else 0 :=
      sum_le_sum fun t ht => point_div (h t ht).2 (h t ht).1
    _ = 2 * ∑ d ∈ U, (↑(#(Q.filter fun t => d ∣ t+x)):ℝ) := by
      rw [← mul_sum,sum_comm]
      simp_rw [sum_boole]
    _ ≤ 2 * ∑ d ∈ U, 4 * (#Q:ℝ) * z * costD d := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun d hd => ?_) (by norm_num)
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hd).1
      exact ratio_denom plan hW hw hf hx hxz h₁ h₂
    _ ≤ 2 * (4 * (#Q:ℝ) * z * 2^(8*A)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (cost_sum _ hj mass) (by positivity)) (by norm_num)
    _ = _ := by rw [pow_add]; unfold Q; ring

end FixedShifts.Screen
