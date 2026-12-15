module
public import MersenneShifts.Detect
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {u v : Word} {J L p i y n M : ℕ}

/-- Only the indicated multiplier may contribute to this column. -/
def Single (u v : Word) (J L p m : ℕ) : Prop :=
  ∀ d ∈ Icc J L, d ∣ m → unitDigit (u d) (m/d-1) ≠ unitDigit (v d) (m/d-1) → m = d*p

theorem Single.step (hp : 0 < p) (hj : 0 < J) (hs : Single u v J L p (n+1))
    (hi : J ≤ i) (hl : i ≤ L) (hn : n+1 = i*p) :
    carry u v J L (n+1) = 2*carry u v J L n +
      (unitDigit (u i) (p-1) - unitDigit (v i) (p-1)) := by
  apply one_step hi hl (by omega) hn
  intro d hd hdd hdi
  by_contra hne
  exact hdi (Nat.eq_of_mul_eq_mul_right hp ((hs d hd hdd hne).symm.trans hn))

theorem Single.cases (hp : 0 < p) (hj : 0 < J) (hs : Single u v J L p (n+1)) :
    carry u v J L (n+1) = 2*carry u v J L n ∨
    ∃ d, n+1 = d*p ∧ carry u v J L (n+1) = 2*carry u v J L n +
        (unitDigit (u d) (p-1) - unitDigit (v d) (p-1)) := by
  by_cases h : ∀ d ∈ Icc J L, d ∣ n+1 →
      unitDigit (u d) ((n+1)/d-1) = unitDigit (v d) ((n+1)/d-1)
  · exact .inl (blank h)
  push Not at h
  obtain ⟨d,hd,hdiv,hne⟩ := h
  have he := hs d hd hdiv hne
  exact .inr ⟨d,he,hs.step hp hj (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 he⟩

def plain (d : ℝ) := d = 0 ∨ d = 1

theorem plain.bound {d : ℝ} (hd : plain d) (q : ℕ) :
    0 ≤ unitDigit d q ∧ unitDigit d q ≤ 1 := by
  rcases hd with rfl|rfl <;> norm_num [unitDigit]

theorem spike (hp : 2 ≤ p) (hj : 0 < J) (hi : J ≤ i) (hl : i ≤ L)
    (hu : u i = 4) (hv : v i = 1) (hu' : plain (u (i+1))) (hv' : plain (v (i+1)))
    (hy : y = i*p)
    (hs : ∀ m, y ≤ m → m ≤ y+2*p-1+M → Single u v J L p m)
    (hc : |carry u v J L (y+2*p-1+M)| ≤ 2^M) : False := by
  have hp' : 0 < p := by omega
  have hy' : 0 < y := hy.symm ▸ Nat.mul_pos (by omega) hp'
  apply detect (c:=carry u v J L) hp _ _ _ _ hc
  · obtain _|y := y
    · omega
    have he := (hs (y+1) le_rfl (by omega)).step hp' hj hi hl hy
    rw [hu,hv] at he
    norm_num [unitDigit] at he
    rw [show p-1=p-2+1 by omega,pow_succ] at he
    omega
  · rcases (hs (y+1) (by omega) (by omega)).cases hp' hj with h|⟨d,hd,_⟩
    · exact h
    have hdi : i < d := Nat.lt_of_mul_lt_mul_right (by omega : i*p < d*p)
    have := Nat.mul_le_mul_right p hdi
    rw [Nat.succ_mul] at this
    omega
  · intro n hn hn'
    rcases (hs (n+1) (by omega) (by omega)).cases hp' hj with h|⟨d,hd,h⟩
    · simp [h]
    have hdi : i < d := Nat.lt_of_mul_lt_mul_right (by omega : i*p < d*p)
    have hdi' : d < i+2 := Nat.lt_of_mul_lt_mul_right (by
      rw [add_mul]; omega : d*p < (i+2)*p)
    rw [show d = i+1 by omega] at h
    have := hu'.bound (p-1)
    have := hv'.bound (p-1)
    rw [abs_le]
    omega
  · intro n hn hn'
    rcases (hs (n+1) (by omega) (by omega)).cases hp' hj with h|⟨d,_,h⟩
    · rw [h,sub_self,abs_zero]; positivity
    have := bit_range (u d) (p-1)
    have := bit_range (v d) (p-1)
    rw [abs_le]
    omega

end MersenneShifts.Stages.Binary
