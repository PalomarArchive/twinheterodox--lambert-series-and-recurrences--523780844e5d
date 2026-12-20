module

public import LambertVariation.Faults

@[expose] public section
noncomputable section
namespace LambertVariation.Mirror.Roster
open Finset Real Filter Congruence Walk
open scoped Classical

variable {N K H Q c j i k : ℕ} {y z : ℝ} (P : Roster N K H Q y)

theorem narrow (i k : ℕ) : Narrow (P.tab.p i) (P.tab.p k) y := by
  refine ⟨(P.prime i).pos,(P.gap k i).trans (add_le_add_right ?_ _)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.low i).le (exp_pos _).le)
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem shift (hd : c ∣ Q) (i j : ℕ) : P.tab.s i j ≡ P.tab.p 0*j [MOD c] := by
  have h := (Nat.modEq_zero_iff_dvd.mpr (P.aligned i)).add ((P.modQ i 0).mul_left j)
  rw [zero_add,mul_comm j (P.tab.p 0)] at h
  exact h.of_dvd hd

theorem unit (hy : 1 ≤ y) (hc : 0 < c) (hm : (c:ℝ) ≤ exp (y/4)) (i : ℕ) :
    (P.tab.p i).Coprime c := by
  apply (P.prime i).coprime_iff_not_dvd.mpr
  intro hd
  have hu : (P.tab.p i:ℝ) ≤ c := by exact_mod_cast Nat.le_of_dvd hc hd
  exact (P.low i).not_ge (hu.trans (hm.trans (exp_le_exp.mpr (by linarith))))

theorem price (hc : (c:ℝ) ≤ exp (y/4)) (hy : (10*N+1:ℝ)*y ≤ z) (hy' : 1 ≤ y) :
    ((c*P.tab.size:ℕ):ℝ) ≤ exp z := by
  have ht : (P.tab.size:ℝ) ≤ exp ((N:ℝ)*(10*y)) := by
    rw [Labels.size,Nat.cast_prod,exp_nat_mul]
    refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun k _ => P.high k)).trans_eq ?_
    rw [prod_const,P.rows,card_range]
  rw [Nat.cast_mul]
  refine (mul_le_mul hc ht (by positivity) (by positivity)).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem short (hy : 1 ≤ y) (hz : 12*y ≤ z) (hh : (H:ℝ) ≤ exp y)
    (i j : ℕ) (hj : j ≤ H) : (P.tab.s i j:ℝ) ≤ exp z := by
  have h1 := mul_le_mul ((Nat.cast_le.mpr hj).trans hh) (P.high i) (by positivity) (by positivity)
  rw [← exp_add] at h1
  have h2 : 2*exp (5*y) ≤ exp (y+10*y) := by
    rw [show y+10*y=6*y+5*y by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (6*y)]) (exp_pos _).le
  rw [Labels.s,Nat.cast_add,Nat.cast_mul]
  refine (add_le_add ((P.small i).trans h2) h1).trans ?_
  rw [← two_mul]
  have he := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp y] : 2 ≤ exp y)
    (exp_pos (y+10*y)).le
  rw [← exp_add] at he
  exact he.trans (exp_le_exp.mpr (by linarith))

theorem distinct (hh : K+1 ≤ H) (hi : i ∈ P.tab.rows) (hk : k ∈ P.tab.rows)
    (hj : j ∈ Icc 1 H) (he : P.tab.s i j = P.tab.s k (K+1)) : j=K+1 ∧ i=k := by
  obtain ⟨h₁,h₂⟩ := P.tab.near i hi k hk j hj _ (P.prime k) (dvd_refl _)
  unfold Labels.s at he
  have hp := (P.prime k).pos
  have ht : j=K+1 := by
    rcases lt_trichotomy j (K+1) with h|h|h
    · have := Nat.mul_le_mul_right (P.tab.p k) (show j+1 ≤ K+1 from h)
      rw [add_mul,one_mul] at this;omega
    · exact h
    have := Nat.mul_le_mul_right (P.tab.p k) (show K+1+1 ≤ j from h)
    rw [add_mul,one_mul] at this;omega
  subst j
  exact ⟨rfl,P.tab.alone i hi k hk _ (mem_Icc.mpr ⟨le_rfl,hh⟩) he⟩

theorem spread (hy : 1 ≤ y) (hz : 12*y ≤ z) (hh : (H:ℝ) ≤ exp y) (ht : K+1 ≤ H) :
    Assignment.spread P.tab ⌊exp z⌋₊ := by
  intro i hi k hk j hj
  have h1 := Nat.le_floor (P.short hy hz hh i j (mem_Icc.mp hj).2)
  have h2 := Nat.le_floor (P.short hy hz hh k _ ht)
  exact ⟨by omega,by omega,P.distinct ht hi hk hj⟩

end LambertVariation.Mirror.Roster
