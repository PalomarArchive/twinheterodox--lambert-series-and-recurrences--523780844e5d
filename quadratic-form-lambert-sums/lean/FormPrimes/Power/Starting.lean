module

public import FormPrimes.Power.Correct

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Sieve
open scoped Classical

variable {a : ℕ → ℤ} {r L M K n p b u v J m : ℕ} {Z D X : ℝ}

namespace Patch
variable (B : Patch a r L Z M)

def usable (t : ℕ) := B.P \ marked B.P (insert t B.E)

theorem size_usable (hz : 1 < Z) (hK : (L:ℝ) ≤ Z^K) (hn : 0 < n) (hl : n ≤ L) :
    B.P.card ≤ (B.usable n).card + (M+1)*K := by
  refine (thin_down ..).trans (Nat.add_le_add_left ((budget_mark B.primes hz (K:=K) ?_).trans
    (Nat.mul_le_mul_right _ ((card_insert_le ..).trans (Nat.add_le_add_right B.size 1)))) _)
  intro d hd
  obtain ⟨h1,h2⟩ : 0 < d ∧ d ≤ L := by
    rcases mem_insert.mp hd with rfl|h
    · exact ⟨hn,hl⟩
    exact B.range _ h
  exact ⟨h1,(Nat.cast_le.mpr h2).trans hK⟩

theorem eligible {t : ℕ} (hp : p ∈ B.usable t) :
    p ∈ B.P ∧ ¬p ∣ t ∧ ∀ e ∈ B.E, ¬p ∣ e := by
  obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
  exact ⟨hp',fun h => hn (marks (mem_insert_self ..) hp' h),
    fun e he h => hn (marks (mem_insert_of_mem he) hp' h)⟩

theorem start (hs : M < (hits (light a D) X).card) (hl : X ≤ L) :
    ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ X ∧ (t.divisors.card:ℝ) ≤ D ∧
      B.g t ≠ 0 ∧ contribution B.g t = B.g t := by
  obtain ⟨w,hw,hE⟩ := not_subset.mp (fun h => hs.not_ge ((card_le_card h).trans B.size))
  obtain ⟨hw',hx,ha,hD⟩ := mem_hits.mp hw
  have he : a w = B.g w := by_contra fun h => hE (B.fixed _ hw'
    (Nat.cast_le.mp (hx.trans hl)) h)
  let S := w.divisors.filter (fun d => B.g d ≠ 0)
  have hS : S.Nonempty := ⟨w,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hw'.ne'⟩,
    by rw [← he];exact ha⟩⟩
  let t := S.min' hS
  obtain ⟨ht,hg⟩ := mem_filter.mp (S.min'_mem hS)
  have hd := (Nat.mem_divisors.mp ht).1
  have hp := Nat.pos_of_mem_divisors ht
  refine ⟨t,hp,(Nat.cast_le.mpr (Nat.le_of_dvd hw' hd)).trans hx,
    (Nat.cast_le.mpr (fewer hd hw')).trans hD,hg,?_⟩
  apply sum_eq_single_of_mem t (Nat.mem_divisors.mpr ⟨dvd_refl _,hp.ne'⟩)
  intro d hd' hne
  by_contra h0
  have h1 := S.min'_le _ (mem_filter.mpr ⟨sub_divisors hd hw' hd',h0⟩)
  exact hne (Nat.le_antisymm (Nat.le_of_dvd hp (Nat.mem_divisors.mp hd').1) h1)

theorem readings (hu : u+J ≤ L) (hv : v+J ≤ L)
    (hs : ∀ i, 0 < i → i ≤ J → Same B.E (u+i) (v+i))
    (hu' : close a b (fun i => u+i) J (1/(b:ℝ)^m/2))
    (hv' : close a b (fun i => v+i) J (1/(b:ℝ)^m/2)) :
    Pair a B.g b u v J m := by
  constructor
  · intro i hi hj
    refine agree_sum (by omega) (by omega) ?_ (hs i hi hj)
    intro d hd h
    apply B.fixed d hd
    rcases h with h|h
    · exact (Nat.le_of_dvd (by omega) h).trans (by omega)
    exact (Nat.le_of_dvd (by omega) h).trans (by omega)
  obtain ⟨x,hx⟩ := hu'
  obtain ⟨y,hy⟩ := hv'
  refine ⟨x-y,?_⟩
  rw [Int.cast_sub,block,block,abs_lt]
  rw [abs_lt] at hx hy
  constructor <;> linarith

end Patch
end PowerClasses
