module

public import PrimePowersLambert.Powers
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import PrimeLambert.Partition

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset


open PrimePowersLambert in
/-- The exponent-one specialization of the prime-power theorem. -/
theorem infinite_support (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, Nat.Prime p → |(w p : ℝ)| ≤ J)
    (hs : ∀ N : ℕ, ∃ p > N, Nat.Prime p ∧ w p ≠ 0) :
    Irrational (series (fun p => (w p : ℝ))) := by
  have e : series (fun p => (w p : ℝ)) = powers 2 {1} (fun _ => w) := by
    rw [powers, sum_singleton, atPower, series]
    apply tsum_congr
    intro p
    by_cases hp : p.Prime <;> simp [kernel, primePart, hp, div_eq_mul_inv]
  rw [e, Irrational]
  rintro ⟨q,hq⟩
  obtain ⟨N,hN⟩ := (rational_powers 2 {1} (fun _ => w) J le_rfl (by simp)
    (fun _ _ => hw)).mp ⟨q,hq.symm⟩
  obtain ⟨p,hp,hpr,hn⟩ := hs N
  exact hn (hN p hp hpr 1 (by simp))

theorem weighted (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J)
    (hc : ContainsClass w) : Irrational (series (fun p => (w p : ℝ))) := by
  refine infinite_support w J (fun p _ => hw p) ?_
  obtain ⟨d,a,hd,ha,h⟩ := hc
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  intro N
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_modEq N hd.ne' hc
  exact ⟨p,hp,hpr,h p hpr ((show p % d = a % d from he).trans (Nat.mod_eq_of_lt (mem_range.mp ha)))⟩

theorem signs (ε : ℕ → ℤ) (he : ∀ p, Nat.Prime p → ε p = 1 ∨ ε p = -1) :
    Irrational (series (fun p => (ε p : ℝ))) := by
  let v := fun p => if Nat.Prime p then ε p else 0
  have eq : series (fun p => (ε p : ℝ)) = series (fun p => (v p : ℝ)) := by
    apply tsum_congr; intro p
    by_cases hp : p.Prime <;> simp [v, hp, kernel]
  rw [eq]
  apply weighted v 1
  · intro p
    by_cases hp : p.Prime
    · rcases he p hp with e|e <;> norm_num [v, hp, e]
    · norm_num [v, hp]
  · refine ⟨1,0,by decide,by simp [reduced],?_⟩
    intro p hp _
    rcases he p hp with e|e <;> simp [v,hp,e]

theorem clearing (s : Finset ℕ) (c : ℕ → ℚ) :
    ∃ (b : ℕ) (v : ℕ → ℤ), b ≠ 0 ∧ ∀ a ∈ s, (v a : ℚ) = b * c a := by
  let b := ∏ a ∈ s, (c a).den
  have hb : b ≠ 0 := prod_ne_zero_iff.mpr fun a _ => (c a).den_nz
  have hex : ∀ a, ∃ z : ℤ, a ∈ s → (z : ℚ) = b * c a := by
    intro a
    by_cases ha : a ∈ s
    · obtain ⟨m,hm⟩ := dvd_prod_of_mem (fun i => (c i).den) ha
      use (m : ℤ) * (c a).num
      intro _
      rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, show b = _ from hm,
        Nat.cast_mul]; ring
    · exact ⟨0,fun h => (ha h).elim⟩
  choose v hv using hex
  exact ⟨b,v,hb,hv⟩

theorem classes (d : ℕ) (hd : 0 < d) : Free d := by
  intro c u he
  have hz : ∀ a ∈ reduced d, c a = 0 := by
    intro a ha
    by_contra hn
    obtain ⟨b,v,hb,hv⟩ := clearing (reduced d) c
    let w := fun p => if p % d ∈ reduced d then v (p % d) else 0
    have ha' : v a ≠ 0 := by
      intro h0
      have hh := hv a ha
      rw [h0, Int.cast_zero] at hh
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hb) hn hh.symm
    have hc : ContainsClass w := ⟨d,a,hd,ha,fun p _ hp => by simpa [w, hp, ha] using ha'⟩
    have hw : ∀ p, |(w p : ℝ)| ≤ ∑ i ∈ reduced d, |(v i : ℝ)| := by
      intro p; unfold w; split
      next hm => exact single_le_sum (f := fun i => |(v i : ℝ)|) (by intros; positivity) hm
      next => rw [Int.cast_zero, abs_zero]; positivity
    apply (weighted w _ hw hc).ne_rat (b * u)
    rw [on_classes] at he
    rw [Rat.cast_mul, Rat.cast_natCast, ← he, series, series, ← tsum_mul_left]
    apply tsum_congr; intro p
    by_cases hp : p % d ∈ reduced d
    · have hh := congrArg (fun x : ℚ => (x : ℝ)) (hv _ hp)
      push_cast at hh
      simp only [w, liftWeight, hp, ↓reduceIte, hh, mul_assoc]
    · simp [w,liftWeight,hp]
  refine ⟨hz, ?_⟩
  have e : (u : ℝ) = 0 := he.symm.trans (sum_eq_zero fun a ha => by rw [hz a ha]; simp)
  exact_mod_cast e

end PrimeLambert
