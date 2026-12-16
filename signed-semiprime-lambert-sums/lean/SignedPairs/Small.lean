module

public import SignedPairs.Rates

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords Filter Topology

def noise (b c C g t d : ℕ) :=
  2*(Grid.cost C (exponent b g) c (4*g):ℝ)*((t:ℝ)^(d-1)+↑(12^g:ℕ)*price 2)

theorem scales {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (c C : ℕ) :
    ∃ g t : ℕ, 0 < t ∧ (C+1)*t^d ≤ b^(4*g+1) ∧
      3*noise b c C g t d < (t:ℝ)^d := by
  obtain ⟨z,hz⟩ := pow_unbounded_of_one_lt C (by omega : 1 < b)
  let U := Grid.cost C (exponent b (d+z)) c (4*(d+z))
  let P := price 2
  have hp : 0 ≤ P := price_nn 2
  let F := 3*2*(U:ℝ)*(1+12^z*P)
  have hl : Tendsto (fun n : ℕ => F*((n:ℝ)^6*(3/4)^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one 6
      (r:=3/4) (by norm_num) (by norm_num)).const_mul F
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_order.mp hl).2 1 zero_lt_one)).exists
  let g := d*n+z
  let t := b^(4*n)
  have ht : 0 < t := by unfold t;positivity
  refine ⟨g,t,ht,?_,?_⟩
  · have hz' : C+1 ≤ b^(4*z+1) := Nat.le_trans hz (Nat.pow_le_pow_right (by omega) (by omega))
    refine (Nat.mul_le_mul_right (t^d) hz').trans ?_
    unfold g t
    rw [← pow_mul,← pow_add,show 4*(d*n+z)+1 = 4*z+1+4*n*d by ring]
  have hc : (Grid.cost C (exponent b g) c (4*g):ℝ) ≤ (U:ℝ)*(n:ℝ)^6 :=
    cost_le b c C g n (d+z) hn (by unfold g;nlinarith)
  have hr : (t:ℝ)^(d-1)+↑(12^g:ℕ)*price 2 ≤ (1+12^z*P)*(3/4)^n*(t:ℝ)^d := by
    unfold g t
    push_cast
    exact ratio hb hd z n P hp
  have hh := mul_lt_mul_of_pos_right he (show 0 < (t:ℝ)^d by positivity)
  rw [one_mul] at hh
  apply lt_of_le_of_lt _ hh
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num))
    hr (by have := price_nn 2;positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  unfold F
  exact le_of_eq (by ring)

theorem distinguish {b d g c C t : ℕ} (ht : 0 < t) (hb : (C+1)*t^d ≤ b^(4*g+1))
    (he : 3*noise b c C g t d < (t:ℝ)^d) {y : ℤ}
    (hl : (t:ℤ)^d ≤ 3*|y|) (hu : |y| ≤ C*(t:ℤ)^d)
    {z : ℤ} (hz : |(b:ℝ)^(4*g+1)*z - (y:ℝ)| ≤ noise b c C g t d) : False := by
  have hh : 3*|(b:ℤ)^(4*g+1)*z-y| < (t:ℤ)^d := by
    exact_mod_cast (show 3*|(b:ℝ)^(4*g+1)*z - (y:ℝ)| < (t:ℝ)^d by linarith)
  by_cases h : z=0
  · simp [h] at hh
    omega
  have hv : (C+1)*(t:ℤ)^d ≤ (b:ℤ)^(4*g+1) := by exact_mod_cast hb
  have hw : (b:ℤ)^(4*g+1) ≤ |(b:ℤ)^(4*g+1)*z| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℤ)^(4*g+1))]
    exact le_mul_of_one_le_right (by positivity) (by have := abs_pos.mpr h;omega)
  have := abs_sub_abs_le_abs_sub ((b:ℤ)^(4*g+1)*z) y
  linarith only [hv,hw,hu,this,hh,show 0 < (t:ℤ)^d by positivity]

end SignedPairs
