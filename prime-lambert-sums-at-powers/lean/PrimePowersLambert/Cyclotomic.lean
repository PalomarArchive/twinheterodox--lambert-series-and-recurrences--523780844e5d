module

public import PrimePowersLambert.Cofactors
public import PrimePowersLambert.Rotation

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset Polynomial

def coefficients (d : ℕ) (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (i p : ℕ) : ℤ :=
  ∑ m ∈ I, a m p * (cofactor d m).coeff i

def coeffBound (d : ℕ) (I : Finset ℕ) (J : ℝ) : ℝ :=
  ∑ m ∈ I, |J| * ∑ i ∈ range d, |((cofactor d m).coeff i:ℝ)|

theorem coeff_control (d : ℕ) (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ)
    (hw : ∀ j ∈ I, ∀ p, Nat.Prime p → |(a j p:ℝ)| ≤ J) :
    ∀ i < d, ∀ p, Nat.Prime p → |(coefficients d I a i p:ℝ)| ≤ coeffBound d I J := by
  intro i hi p hp
  rw [coefficients,Int.cast_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro m hm
  rw [Int.cast_mul,abs_mul]
  exact mul_le_mul ((hw m hm p hp).trans (le_abs_self _))
    (single_le_sum (f := fun j => |((cofactor d m).coeff j:ℝ)|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr hi)) (abs_nonneg _) (abs_nonneg _)

theorem combine_cyclotomic (d b p : ℕ) (I : Finset ℕ) (a : ℕ → ℕ → ℤ)
    (hb : 2 ≤ b) (hd : 0 < d) (hv : ∀ m ∈ I, m ∣ d) :
    component (b:ℝ)⁻¹ (rotated d (coefficients d I a)) 0 p =
      ∑ m ∈ I, (primePart (a m) p:ℝ) / (cyclotomic m ℝ).eval ((b:ℝ)^p) := by
  rw [rotated_component _ _ _ _ hb hd]
  by_cases hp : p.Prime
  · simp only [primePart,ite_eq_left hp,coefficients,Int.cast_sum,Int.cast_mul,sum_mul]
    rw [sum_comm,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro m hm
    rw [cofactor_real d m b p hd (hv m hm) hb hp.pos,div_eq_mul_inv]
  simp [primePart,hp]

theorem cyc_converges (b m : ℕ) (a : ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b) (hm : 0 < m)
    (hw : ∀ p, Nat.Prime p → |(a p:ℝ)| ≤ J) :
    Summable (fun p => (primePart a p:ℝ) / (cyclotomic m ℝ).eval ((b:ℝ)^p)) := by
  let w := fun _ : ℕ => a
  have hc := regular_rotated _ _ _ hm (coeff_control m {m} w J (fun _ _ => hw))
  obtain ⟨hr,hr',_⟩ := base b hb
  have h : Summable (component (b:ℝ)⁻¹ (rotated m (coefficients m {m} w)) 0) :=
    (entries _ _ _ _ hc hr (by linarith) 0).prod_symm.prod
  apply h.congr
  intro p
  rw [combine_cyclotomic m b p {m} w hb hm (by simp),sum_singleton]

theorem rational_cyclotomic (b : ℕ) (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b)
    (hI : ∀ m ∈ I, 0 < m) (hw : ∀ m ∈ I, ∀ p, Nat.Prime p → |(a m p:ℝ)| ≤ J) :
    (∃ q : ℚ, ∑ m ∈ I, cycValue b m (a m) = q) ↔ stops I a := by
  let d := modulus I
  have hd : 0 < d := prod_pos hI
  have hv : ∀ m ∈ I, m ∣ d := fun m hm => dvd_prod_of_mem (fun i => i) hm
  have he : ∑ m ∈ I, cycValue b m (a m) = numerators b d (coefficients d I a) := by
    unfold cycValue
    rw [← Summable.tsum_finsetSum (f := fun m p =>
      (primePart (a m) p:ℝ) / (cyclotomic m ℝ).eval ((b:ℝ)^p))
      (fun m hm => cyc_converges _ _ _ _ hb (hI m hm) (hw m hm))]
    apply tsum_congr
    intro p
    rw [← combine_cyclotomic _ _ _ _ _ hb hd hv,rotated_component _ _ _ _ hb hd]
  rw [he,rational_numerators _ _ _ _ hb hd (coeff_control _ _ _ _ hw)]
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    intro p h hp
    exact cofactor_independent _ I (fun m => a m p) hd hI hv
      (fun i hi => hN p h hp i (mem_range.mpr hi))
  rintro ⟨N,hN⟩
  refine ⟨N,?_⟩
  intro p h hp i _
  exact sum_eq_zero (fun m hm => by rw [hN p h hp m hm,zero_mul])

theorem independent_cyclotomic (b : ℕ) (I : Finset ℕ) (P : ℕ → Set ℕ)
    (q : ℕ → ℚ) (r : ℚ) (hb : 2 ≤ b) (hI : ∀ m ∈ I, 0 < m)
    (hp : ∀ m ∈ I, (P m).Infinite ∧ ∀ p ∈ P m, Nat.Prime p)
    (h : (r:ℝ) + ∑ m ∈ I, (q m:ℝ) * cycValue b m (choosePrimes (P m)) = 0) :
    r = 0 ∧ ∀ m ∈ I, q m = 0 := by
  apply independent (cycValue b) I P q r hp _ _ h
  · intro j _ z
    rw [cycValue,cycValue,← tsum_mul_left]
    apply tsum_congr
    intro p
    by_cases hv : p.Prime <;> simp [primePart,hv,mul_div_assoc]
  intro a J hw
  exact (rational_cyclotomic b I a J hb hI hw).mp

end PrimePowersLambert
