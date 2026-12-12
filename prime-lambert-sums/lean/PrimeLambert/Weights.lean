module

public import PrimeLambert.Criterion
public import PrimeLambert.Partition

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset


theorem weighted (h : ClassEstimates) (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J)
    (hc : ContainsClass w) : Irrational (series (fun p => (w p : ℝ))) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hq
  let v := fun p => b * w p
  have hv : ∀ p, |(v p : ℝ)| ≤ |(b : ℝ)| * J := by
    intro p; unfold v
    rw [Int.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hw p) (abs_nonneg _)
  obtain ⟨d,r,hd,hr,he⟩ := hc
  have hc' : ContainsClass v :=
    ⟨d,r,hd,hr,fun p hp hm => mul_ne_zero hb (he p hp hm)⟩
  apply nonintegral v _ hv (h v ⟨_,hv⟩ hc')
  use a
  have bb : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hh : series (fun p => (v p : ℝ)) = (b : ℝ) * series (fun p => (w p : ℝ)) := by
    simp only [series, v, Int.cast_mul, mul_assoc, tsum_mul_left]
  rw [hh, hq]; field_simp

theorem signs (h : ClassEstimates) (ε : ℕ → ℤ) (he : ∀ p, Nat.Prime p → ε p = 1 ∨ ε p = -1) :
    Irrational (series (fun p => (ε p : ℝ))) := by
  let v := fun p => if Nat.Prime p then ε p else 0
  have eq : series (fun p => (ε p : ℝ)) = series (fun p => (v p : ℝ)) := by
    apply tsum_congr; intro p
    by_cases hp : p.Prime <;> simp [v, hp, kernel]
  rw [eq]
  apply weighted h v 1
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

theorem classes (h : ClassEstimates) (d : ℕ) (hd : 0 < d) : Free d := by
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
    apply (weighted h w _ hw hc).ne_rat (b * u)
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
