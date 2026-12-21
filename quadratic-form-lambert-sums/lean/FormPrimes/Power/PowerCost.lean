module

public import FormPrimes.Power.Fibers

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Real Sieve UnitsPower

variable {D n Q : ℕ} {F B C : ℝ}

/-- A constant independent of the search length and modulus. -/
theorem power_cost (D : ℕ) (hD : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → weight (4*D) n ≤ C*(n:ℝ)^(1/4:ℝ) := by
  have hg : (1:ℝ) ≤ 4*D := by exact_mod_cast (show 1 ≤ 4*D by omega)
  obtain ⟨C,hc,h⟩ := weight_count hg
  refine ⟨C,hc,fun n hn => ?_⟩
  refine le_trans ?_ (h n hn)
  exact single_le_sum (f:=weight (4*D)) (fun _ _ => by unfold weight; positivity)
    (Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩)

namespace Law
variable {ι : Type} {T : Finset ι} {y : ι → ℕ} (u : Law T y Q F B) [NeZero n]
include u

theorem powers (hc : n.Coprime Q) (hf : (n:ℝ) ≤ F) (hD : 0 < D) (a : ZMod n)
    (hb : 0 ≤ B) (h : weight (4*D) n ≤ C*(n:ℝ)^(1/4:ℝ)) :
    ((T.filter fun v => (y v:ZMod n) ∈ fiber D a).card:ℝ) ≤
      C*B/√n * T.card := by
  have ht := u.classes hc hf (fiber D a) (fun _ hx => (mem_filter.mp hx).2.1)
  refine ht.trans ?_
  have he := (UnitsPower.price hD a).trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _))
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  calc
    _ = ((fiber D a).card:ℝ) / n.totient * (B * (n:ℝ)^(1/4:ℝ)) * T.card := by ring
    _ ≤ C*(n:ℝ)^(1/4:ℝ)/n * (B * (n:ℝ)^(1/4:ℝ)) * T.card := by gcongr
    _ = _ := by
      rw [sqrt_eq_rpow,show (1/2:ℝ)=1/4+1/4 by norm_num,rpow_add hn]
      have hp := rpow_pos_of_pos hn (1/4:ℝ)
      have hh : ((n:ℝ)^(1/4:ℝ))^4 = n := by
        rw [← rpow_mul_natCast hn.le,show (1/4:ℝ)*↑(4:ℕ)=1 by norm_num,rpow_one]
      field_simp
      ring_nf
      rw [hh]; ring

end Law

end PowerClasses
