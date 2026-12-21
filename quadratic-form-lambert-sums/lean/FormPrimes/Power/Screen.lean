module

public import FormPrimes.Power.Certificate
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace PowerClasses.Sieve
open Finset
open scoped Classical

/-- A second invariant for the sieve with all forbidden residues equal to zero.
Test it against any sequence whose sums over multiples are uniformly small. -/
def Quiet (R : ℕ) (w : ℕ → ℂ) (B : ℝ) :=
  ∀ d : ℕ, 0 < d → ‖∑ n ∈ range R with d ∣ n, w n‖ ≤ B

structure Screen (A : ℕ → Finset ℕ) (S : Finset ℕ) (f : Weight) (x B : ℝ) : Prop where
  cert : Cert S f x B
  quiet : (∀ p ∈ S, A p = {0}) → ∀ ⦃R : ℕ⦄ ⦃w : ℕ → ℂ⦄ ⦃C : ℝ⦄, 0 ≤ C →
    Quiet R w C → Quiet R (fun n => f n * w n) (B*C)

namespace Screen
variable {A : ℕ → Finset ℕ} {S T : Finset ℕ} {f g : Weight} {x y B C : ℝ}

theorem dist (hf : Screen A S f x B) : Dist S f x B := hf.cert.dist

theorem zero (A : ℕ → Finset ℕ) (S : Finset ℕ) : Screen A S 0 0 0 :=
  ⟨Cert.zero _,by intro _ _ _ _ _ _ _ _; simp⟩

theorem one (A : ℕ → Finset ℕ) (S : Finset ℕ) : Screen A S 1 1 1 :=
  ⟨Cert.one _,by intro _ _ _ _ _ h; simpa using h⟩

theorem weaken (hf : Screen A S f x B) (h : S ⊆ T) (hb : B ≤ C) :
    Screen A T f x C := by
  refine ⟨hf.cert.weaken h hb,?_⟩
  intro hs R w D hd hw d h0
  exact (hf.quiet (fun _ hp => hs _ (h hp)) hd hw d h0).trans (mul_le_mul_of_nonneg_right hb hd)

theorem sub (hf : Screen A S f x B) (hg : Screen A S g y C) :
    Screen A S (f-g) (x-y) (B+C) := by
  refine ⟨hf.cert.sub hg.cert,?_⟩
  intro hs R w D hd hw d h0
  simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (hf.quiet hs hd hw d h0) (hg.quiet hs hd hw d h0))

theorem mul (hf : Screen A S f x B) (hg : Screen A T g y C) (h : Disjoint S T)
    (hc : 0 ≤ C) (ht : ∀ p ∈ T, Nat.Prime p) : Screen A (S ∪ T) (f*g) (x*y) (B*C) := by
  refine ⟨hf.cert.mul hg.cert h hc ht,?_⟩
  intro hs R w D hd hw
  simp only [Pi.mul_apply,Complex.ofReal_mul,mul_assoc]
  exact hf.quiet (fun _ hp => hs _ (mem_union_left _ hp)) (mul_nonneg hc hd)
    (hg.quiet (fun _ hp => hs _ (mem_union_right _ hp)) hd hw)

theorem hit (A : ℕ → Finset ℕ) {p : ℕ} (hp : Nat.Prime p) :
    Screen A {p} (Sieve.hit p (A p)) (((A p).card:ℝ) / p) (A p).card := by
  refine ⟨Cert.hit hp _,?_⟩
  intro hs R w D hd hw d h0
  have he := hs p (mem_singleton_self p)
  rw [he,card_singleton,Nat.cast_one,one_mul]
  have hu : ∀ n, (Sieve.hit p {0} n:ℂ) * w n = if p ∣ n then w n else 0 := by
    intro n
    by_cases h : p ∣ n <;> simp [Sieve.hit,mark,Nat.modEq_zero_iff_dvd,h]
  simp only [hu,← sum_filter,filter_filter,← Nat.lcm_dvd_iff]
  exact hw _ (Nat.lcm_pos h0 hp.pos)

end Screen
end PowerClasses.Sieve
