module

public import ReciprocalMass.Reading

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Scale
open scoped Classical

variable {a : ℕ → ℤ} {C x y : ℕ}

theorem extra_cost (ha : ∀ d, |a d| ≤ C) (hx : 0 < x) (hy : y ∣ x ∨ y = 0)
    {S : Finset ℕ} (hs : ∀ v ∈ x.divisors, ¬ v ∣ y ∨ y = 0 → a v ≠ 0 → v ∈ S) :
    |(contribution a x:ℝ) - contribution a y| ≤ C * ∑ v ∈ S, mark (v ∣ x) := by
  have h : y.divisors ⊆ x.divisors := by
    rcases hy with h|rfl
    · exact Nat.divisors_subset_of_dvd hx.ne' h
    simp
  let F := (x.divisors \ y.divisors).filter (fun v => a v ≠ 0)
  have hf : F ⊆ S := by
    intro v hv
    obtain ⟨hv',ha'⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv'
    exact hs _ h₁ (or_iff_not_imp_right.mpr fun hn hd => h₂ (Nat.mem_divisors.mpr ⟨hd,hn⟩)) ha'
  have he : ∑ v ∈ F, (a v:ℝ) = (contribution a x:ℝ) - contribution a y := by
    rw [contribution,contribution,Int.cast_sum,Int.cast_sum,← sum_sdiff_eq_sub h]
    exact sum_subset (filter_subset ..) (fun v hv hh => Int.cast_eq_zero.mpr
      (by_contra fun hn => hh (mem_filter.mpr ⟨hv,hn⟩)))
  rw [← he,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg hf fun _ _ _ => mul_nonneg (by positivity) (mark_nn _)))
  intro v hv
  rw [mark_yes (Nat.mem_divisors.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1,mul_one]
  exact_mod_cast ha v

namespace Reading
variable (A : Reading) {n j : ℕ}

def target (j : ℕ) := if j ≤ A.J then A.d j else 0
def loss (j n : ℕ) := |(contribution A.coeff (n+j):ℝ) - contribution A.coeff (A.target j)|

theorem from_hits (ha : ∀ d, |A.coeff d| ≤ C) (hj : 0 < j)
    (S : Finset ℕ) (hd : ∀ n ∈ range A.R, A.pass A.site n → A.target j ∣ n+j ∨ A.target j = 0)
    (hs : ∀ n ∈ range A.R, A.pass A.site n → ∀ v ∈ (n+j).divisors,
      ¬ v ∣ A.target j ∨ A.target j = 0 → A.coeff v ≠ 0 → v ∈ S) :
    A.count A.site (A.loss j) ≤ C * ∑ v ∈ S, A.hits A.site j v := by
  unfold Window.hits Window.count
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_sum,mul_left_comm]
  by_cases h : A.pass A.site n
  · exact mul_le_mul_of_nonneg_left (extra_cost ha (by omega) (hd n hn h) (hs n hn h)) (mark_nn _)
  rw [mark_no h,zero_mul,zero_mul]

theorem loss_early (ha : ∀ d, |A.coeff d| ≤ C) (hj : j ∈ Icc 1 A.J) :
    A.count A.site (A.loss j) ≤ C * (A.base * (40*cap A.C j*A.δ)) := by
  have hj' := A.first_j hj
  have he : A.target j = A.d j := ite_eq_left (mem_Icc.mp hj).2
  have hp := (mem_Icc.mp hj).1
  refine le_trans (A.from_hits ha hp A.initial ?_ ?_) (mul_le_mul_of_nonneg_left
    (A.early hp (A.short_j hj') (A.cap_ge j) (A.entry j hj') A.local_zone A.rpos
      A.rlow A.rwidth (filter_subset ..) fun _ h => (mem_filter.mp h).2) (by positivity))
  · intro n _ hn
    rw [he,← A.prescribed j hj n hn.1]
    exact Or.inl (Nat.gcd_dvd_left ..)
  intro n hn h v hv hd hc
  apply A.first_member hn hj h hv _ hc
  rw [he] at hd
  exact hd.resolve_right (by
    rw [← A.prescribed j hj n h.1]
    exact (Nat.gcd_pos_of_pos_right _ A.pos).ne')

theorem loss_late (ha : ∀ d, |A.coeff d| ≤ C) (hj : j ∈ Icc 1 A.H) (hl : A.J < j) :
    A.count A.site (A.loss j) ≤ C * (A.base * (20*cap A.C j*A.P*exp (A.J/5))) := by
  have hp := (mem_Icc.mp hj).1
  refine le_trans (A.from_hits ha hp A.later (fun _ _ _ => Or.inr
    (ite_eq_right (not_le.mpr hl))) (fun _ hn _ _ hv _ hc => A.member hn hj hv hc))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact A.late hp (A.short_j hj) (A.cap_ge j) (A.entry j hj) A.zone A.r₀pos A.r₀low A.power
    A.global_mass A.smallD A.bigD (filter_subset ..) fun _ h => (mem_filter.mp h).2

end Reading
end ReciprocalMass.Sieve
