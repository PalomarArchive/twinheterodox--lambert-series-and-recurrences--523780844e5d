module
public import FixedShifts.Euler
public import Mathlib.Data.Nat.GCD.Prime

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open PrimeWords.Screen CoprimeSums.Sieve Finset
variable {S : Finset ℕ} {B : ℕ → Finset ℕ} {X W x d : ℕ}

/-- Sifting an arbitrary divisor condition. The overlap with the
progression modulus costs at most the positive offset. -/
theorem ratio_denom (plan : Plan B S X) (hW : 0 < W) (hw : 2*W ≤ X) (hf : Free S W)
    {z : ℕ} (hx : x = 0 → W ≤ z) (hxz : x ≤ z) (hd : 0 < d) (h : d ≤ 2*X^2) :
    (↑(#((Pool B S X W 0).filter fun t => d ∣ t+x)) : ℝ) ≤
      4 * ↑(#(Pool B S X W 0)) * z * costD d := by
  let Q := Pool B S X W 0
  let F := Q.filter fun t => d ∣ t+x
  have nn := cost_nonneg d
  rcases F.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · change (#F:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨ha',hda⟩ := mem_filter.mp ha
  have hwa : a ≡ 0 [MOD W] := (mem_filter.mp ha').2.1
  have hg : W.gcd d ≤ z := by
    by_cases hz : x = 0
    · exact (Nat.gcd_le_left d hW).trans (hx hz)
    refine le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) ?_) hxz
    exact (Nat.dvd_add_right ((Nat.gcd_dvd_left W d).trans
      (Nat.modEq_zero_iff_dvd.mp hwa))).mp ((Nat.gcd_dvd_right W d).trans hda)
  let m := W.lcm d
  have hm : 0 < m := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hW.ne' hd.ne')
  have inc : F ⊆ sample id B (S \ d.primeFactors) (X^4) m a := by
    intro t ht
    obtain ⟨ht',htd⟩ := mem_filter.mp ht
    obtain ⟨hl,he,hb⟩ := mem_filter.mp ht'
    exact mem_filter.mpr ⟨hl,Nat.mod_lcm (he.trans hwa.symm)
      (Nat.ModEq.add_right_cancel' x ((Nat.modEq_zero_iff_dvd.mpr htd).trans
        (Nat.modEq_zero_iff_dvd.mpr hda).symm)), fun p hp => hb p (mem_sdiff.mp hp).1⟩
  have hf' : Free (S \ d.primeFactors) m := by
    intro p hp
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hp
    have pr := plan.prime p hi
    exact (pr.coprime_iff_not_dvd.mpr (pr.not_dvd_lcm
      (pr.coprime_iff_not_dvd.mp (hf p hi).symm)
      (fun hpd => hj (Nat.mem_primeFactors.mpr ⟨pr,hpd,hd.ne'⟩)))).symm
  have size : m ≤ X^3 := by
    calc
      m ≤ W*d := Nat.le_of_dvd (Nat.mul_pos hW hd) (Nat.lcm_dvd_mul W d)
      _ ≤ W*(2*X^2) := Nat.mul_le_mul_left W h
      _ = 2*W*X^2 := by ring
      _ ≤ X*X^2 := Nat.mul_le_mul_right _ hw
      _ = _ := by ring
  have htop := (plan.bound _ sdiff_subset _ a hm size hf').2
  have hbot := (plan.bound S (by rfl) _ 0 hW
    ((Nat.le_of_dvd hm (Nat.dvd_lcm_left W d)).trans size) hf).1
  have hV : (X:ℝ)^4 / W * V id B S ≤ 2*(#Q:ℝ) := by
    change _ ≤ 2 * C id B S (X^4) W 0
    linarith
  have prod : (W:ℝ)*d = (W.gcd d:ℝ)*m := by exact_mod_cast (Nat.gcd_mul_lcm W d).symm
  refine le_trans (Nat.cast_le.mpr (card_le_card inc)) (htop.trans ?_)
  calc
    _ ≤ 2 * ((X:ℝ)^4/m) * (2^#d.primeFactors * V id B S) :=
      mul_le_mul_of_nonneg_left (lose plan.val) (by positivity)
    _ = 2 * ((X:ℝ)^4/W*V id B S) * (W.gcd d:ℝ) * costD d := by
      unfold costD
      field_simp
      linear_combination (X:ℝ)^4 * V id B S * prod
    _ ≤ 2 * (2*(#Q:ℝ)) * z * costD d := by
      have hv := plan.val.bounds.1
      gcongr
    _ = _ := by unfold Q; ring

end FixedShifts.Screen
