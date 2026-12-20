module

public import LambertVariation.Reservoir

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve Filter
open scoped Classical BigOperators

variable {k w R M P Q : ℕ} {y : ℝ}

theorem room (hy : 200 ≤ y) : 4*exp (8*y)*(10*y) ≤ exp (9*y) := by
  rw [show 9*y=8*y+(y/2+y/2) by ring,exp_add,exp_add]
  have ha := Real.add_one_le_exp (y/2)
  have hb : 40*y ≤ exp (y/2)*exp (y/2) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hb (exp_pos (8*y)).le]

theorem box_limits (hy : 200 ≤ y) :
    exp y ≤ (⌈exp y⌉₊:ℝ) ∧ (⌈exp y⌉₊:ℝ) ≤ exp (2*y) ∧
    exp (9*y) ≤ (⌊exp (10*y)⌋₊:ℝ) ∧ (⌊exp (10*y)⌋₊:ℝ) ≤ exp (10*y) := by
  have hd (u : ℝ) (hu : 0 ≤ u) : exp u + 1 ≤ exp (u+y) := by
    rw [exp_add]
    nlinarith [add_one_le_exp y,add_one_le_exp u]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
      ((hd y (by linarith)).trans_eq (by rw [two_mul])),
    by linarith [Nat.lt_floor_add_one (exp (10*y)),
      show exp (9*y)+1 ≤ exp (10*y) by convert hd (9*y) (by linarith) using 2; ring],
    Nat.floor_le (exp_pos _).le⟩

theorem space {a : ℕ} (hm : (M:ℝ) ≤ exp y) (ha : (a:ℝ) ≤ exp y)
    (hr : (R:ℝ) ≤ exp (2*y)) : (↑(M*(a*R)):ℝ) ≤ exp (4*y) := by
  push_cast
  rw [show 4*y=y+(y+2*y) by ring,exp_add,exp_add]
  exact mul_le_mul hm (mul_le_mul ha hr (by positivity) (by positivity))
    (by positivity) (by positivity)

theorem constant_bound (a : ℝ) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, a ≤ exp (y/(2*speed k)) := by
  have hd : 0 < speed k := by linarith [fast k]
  exact (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const
    (show 0 < 2*speed k by positivity))).eventually (eventually_ge_atTop a)

namespace Pattern
variable (A : Pattern k)

theorem find (hrem : Removal) :
    ∀ᶠ y : ℝ in atTop, ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ exp (y/(2*speed k)) →
    ∃ R P M : ℕ, 0 < M ∧ Q ∣ M ∧ (M:ℝ) ≤ exp y ∧ (R:ℝ) ≤ exp (2*y) ∧
      (P:ℝ) ≤ exp (10*y) ∧ A.witness R M P (exp (8*y)) := by
  obtain ⟨w,N,hw,η,hη,hs⟩ := A.sufficient hrem
  have hd : 0 < speed k := by linarith [fast k]
  filter_upwards [eventually_ge_atTop (200:ℝ),eventually_ge_atTop (speed k),
    constant_bound w.factorial k,constant_bound A.ceiling k,constant_bound N k,
    constant_bound (3^Fintype.card (Vertex k)/(η/2)) k] with y hy hy' hw' hu hn ha Q hq hq'
  let t := y/speed k
  have ht : 1 ≤ t := (le_div_iff₀ hd).mpr (by linarith)
  have he : speed k*t=y := mul_div_cancel₀ _ hd.ne'
  have hty : t ≤ y := by nlinarith only [he,ht,fast k]
  have hh : y/(2*speed k) = t/2 := by unfold t;ring
  have hm : (↑(w.factorial*Q):ℝ) ≤ exp y := by
    push_cast
    refine (mul_le_mul hw' hq' (by positivity) (by positivity)).trans ?_
    rw [← exp_add,exp_le_exp,hh];linarith
  obtain ⟨hr,hr',hp,hp'⟩ := box_limits hy
  have hh' := exp_le_exp.mpr (show y/(2*speed k) ≤ t by rw [hh];linarith)
  have hww := hh'.trans (exp_le_exp.mpr hty)
  have h4 : (4:ℝ) ≤ ⌊exp (10*y)⌋₊ := le_trans
    (by linarith [add_one_le_exp (9*y)]) hp
  have hl : log ↑⌊exp (10*y)⌋₊ ≤ 10*speed k*t := by
    rw [mul_assoc,he]
    exact (log_le_iff_le_exp (by linarith)).mpr hp'
  refine ⟨_,_,w.factorial*Q,Nat.mul_pos (Nat.factorial_pos _) hq,dvd_mul_left ..,hm,hr',hp',
    hs ht ?_ (by rw [he]; exact hr) ?_ (exp_le_exp.mpr (by linarith)) ?_
      (reservoir_many (by exact_mod_cast h4) hl (exp_pos _).le ?_) (dvd_mul_right ..) ?_⟩
  · exact_mod_cast (hn.trans hww).trans hr
  · rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp (ha.trans hh')
  · exact (exp_le_exp.mpr (by nlinarith [fast k])).trans hp
  · rw [mul_assoc 10,he]; exact (room hy).trans hp
  · exact_mod_cast (space hm (hu.trans hww) hr').trans ((exp_le_exp.mpr (by linarith)).trans hp)

end Pattern
end LambertVariation.Mesh
