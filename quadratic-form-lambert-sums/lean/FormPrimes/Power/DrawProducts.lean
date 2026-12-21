module

public import FormPrimes.Power.Low

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

abbrev Draws (P : Finset ℕ) (k : ℕ) := Fin k → P

namespace Draws
variable {P : Finset ℕ} {k N : ℕ}

def result (v : Draws P k) := ∏ i, (v i : ℕ)

def paths (P : Finset ℕ) (k n : ℕ) :=
  (univ : Finset (Draws P k)).filter (fun v => result v = n)

theorem size (P : Finset ℕ) (k : ℕ) : Fintype.card (Draws P k) = P.card ^ k := by
  simp [Draws]

theorem collision (h : ∀ p ∈ P, Nat.Prime p) (k n : ℕ) :
    (paths P k n).card ≤ k^k := by
  by_cases he : (paths P k n).Nonempty
  · obtain ⟨w,hw⟩ := he
    let t := fun g : Fin k → Fin k => fun i => w (g i)
    have ht : paths P k n ⊆ univ.image t := by
      intro v hv
      have hh : result v = result w := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
      have hvw (i : Fin k) : ∃ j : Fin k, w j = v i := by
        have hp := h _ (v i).property
        have hd : (v i:ℕ) ∣ result w := hh ▸ dvd_prod_of_mem (fun j => (v j:ℕ)) (mem_univ i)
        obtain ⟨j,_,hj⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) (fun j => (w j:ℕ))).mp hd
        exact ⟨j,Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp (h _ (w j).property)).mp hj).symm⟩
      choose g hg using hvw
      exact mem_image.mpr ⟨g,mem_univ _,funext hg⟩
    exact (card_le_card ht).trans (card_image_le.trans (by simp))
  simp [not_nonempty_iff_eq_empty.mp he]

theorem lands (h : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, p ≤ N)
    (v : Draws P k) : result v ∈ Icc 1 (N^k) := by
  refine mem_Icc.mpr ⟨prod_pos (fun i _ => (h _ (v i).property).pos),?_⟩
  simpa [result] using (prod_le_prod  (s:=(univ:Finset (Fin k))) (f:=fun i => (v i:ℕ))
    (g:=fun _ => N) fun i _ => ht _ (v i).property)

theorem fibers {M : Type} [AddCommMonoid M] (h : ∀ p ∈ P, Nat.Prime p)
    (ht : ∀ p ∈ P, p ≤ N) (k : ℕ) (g : ℕ → M) :
    ∑ n ∈ Icc 1 (N^k), (paths P k n).card • g n = ∑ v : Draws P k, g (result v) := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to
    (fun (v : Draws P k) _ => lands h ht v) (fun v => g (result v)))
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_const]
  exact sum_congr rfl fun v hv => congrArg g (mem_filter.mp hv).2.symm

theorem l2 (h : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, p ≤ N) (k : ℕ) :
    ∑ n ∈ Icc 1 (N^k), ‖((paths P k n).card:ℂ)‖^2 ≤ (k:ℝ)^k * (P.card:ℝ)^k := by
  have hs : ∑ n ∈ Icc 1 (N^k), ((paths P k n).card:ℝ) = (P.card:ℝ)^k := by
    simpa [size,nsmul_eq_mul] using fibers h ht k (fun _ => (1:ℝ))
  rw [← hs,mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [Complex.norm_natCast,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast collision h k n) (by positivity)

theorem mean_power (P : Finset ℕ) (k : ℕ) (x : Tone) :
    ∑ v : Draws P k, x.atNat (result v) = (∑ p ∈ P, x.atNat p)^k := by
  rw [← sum_attach P x.atNat]
  change _ = (∑ p : P, x.atNat p)^k
  rw [Fintype.sum_pow]
  exact sum_congr rfl fun v _ => by simp [Tone.atNat,result,Nat.cast_prod,map_prod]

theorem moment_eq (h : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, p ≤ N) (k : ℕ) (x : Tone) :
    ∑ n ∈ Icc 1 (N^k), ((paths P k n).card:ℂ) * x.atNat n =
      (∑ p ∈ P, x.atNat p)^k := by
  simpa [nsmul_eq_mul,mean_power] using fibers h ht k x.atNat

end Draws
end PowerClasses
