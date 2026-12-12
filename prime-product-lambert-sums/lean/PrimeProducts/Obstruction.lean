module

public import PrimeProducts.Scales

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

theorem forbidden (x u v A B E : ℝ) (w : ℤ) (hb : 1 ≤ B)
    (hl : u ≤ B * |x|) (hh : |x| ≤ A * u) (hv : (A+1)*u < v)
    (he : |v*w - x| ≤ E) (he' : B*E < u) : False := by
  have hw : w ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,mul_zero,zero_sub,abs_neg] at he
    exact he'.not_ge (hl.trans (mul_le_mul_of_nonneg_left he (by linarith)))
  have h₁ : (1:ℝ) ≤ |(w:ℝ)| := by exact_mod_cast Int.one_le_abs hw
  have h₂ : v ≤ |v*w| := by
    rw [abs_mul]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h₁)
  have h₃ := abs_sub_abs_le_abs_sub (v*w) x
  have h₄ := le_mul_of_one_le_left ((abs_nonneg _).trans he) hb
  linarith

theorem obstruction (b : ℕ) (hb : 2 ≤ b) (I : Finset ℕ) (z : ℕ → ℤ)
    (hn : ∃ j ∈ I, 2 ≤ j ∧ z j ≠ 0)
    (hi : ∀ n, ∃ w : ℤ, series b I z n = w) : False := by
  obtain ⟨d,hd,h⟩ := degree I z hn
  let A := mass I z * 2^d
  obtain ⟨C,hC⟩ := exists_nat_gt (A+1)
  have hC' : A+1 < (b:ℝ)^(4*C+1) := by
    apply hC.trans_le
    exact_mod_cast (Nat.lt_two_pow_self (n:=C)).le.trans
      ((Nat.pow_le_pow_left hb C).trans (Nat.pow_le_pow_right (by omega) (by omega : C ≤ 4*C+1)))
  obtain ⟨l,hl⟩ := exists_nat_gt (slack d * mass I z * 2^(d-1))
  let E := ∑' k, envelope d k
  obtain ⟨N,hN⟩ := small_error d b C (slack d * mass I z * E) hb
  obtain ⟨g,T,hg,hg',hy,hj,ht,hc,hK,h₁,h₂,h₃⟩ := parameters d b C (N+l) hb hd
  obtain ⟨S,c,m,hs,hm,hb',ha,hw⟩ := design g T hg' hc ht hK
  have he : 4*(2^(g^3))^32 ≤ 2^(2+g^3*32) := by rw [pow_add,pow_mul];exact le_rfl
  obtain ⟨w,hw'⟩ := near_multiple h hb (by positivity) h₁ he h₂ hw hm hb' ha hi
  let n := (m c+(4*g+1)).primeFactors.card
  have hlow : T ≤ n := hw.low
  have hhigh : n ≤ T+T := hw.high.trans (Nat.add_le_add_left hj _)
  have hpos : 0 < T := by omega
  have hv : |markedValue I z m (4*g) c| = |(form I z n:ℝ)| := by
    have hsign : |(c.2.2:ℝ)| = 1 := by exact_mod_cast (hb' c hm).2
    rw [markedValue,abs_mul,hsign,one_mul]
  refine forbidden _ ((T:ℝ)^d) _ A (slack d) _ w ?_ ?_ ?_ ?_ hw' ?_
  · unfold slack
    have hfact : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) hfact
  · rw [hv]
    apply dominant I z d n T h hd hy hlow hhigh
    have := Nat.le_self_pow (by decide : 4 ≠ 0) g
    exact hl.le.trans (by exact_mod_cast (show l ≤ T by omega))
  · rw [hv]
    unfold A
    rw [mul_assoc,← mul_pow]
    exact form_bound _ _ _ n _ h.2.2 (by exact_mod_cast (show n ≤ 2*T by omega))
      (by exact_mod_cast (show 1 ≤ 2*T by omega))
  · rw [h₃]
    exact mul_lt_mul_of_pos_right hC' (by positivity)
  · rw [hs,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    have hh := hN g T (by omega) h₃
    unfold E at hh
    convert hh using 1
    ring

theorem independent (b : ℕ) (I : Finset ℕ) (q : ℕ → ℚ) (r : ℚ)
    (hb : 2 ≤ b) (hi : ∀ j ∈ I, 0 < j)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 :=
  reduction b hb (obstruction b hb) I q r hi h

end PrimeProducts
