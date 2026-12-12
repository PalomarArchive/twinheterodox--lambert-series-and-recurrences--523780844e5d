module

public import PrimePowersLambert.Scale

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def ray (r : ℝ) (e n i : ℕ) : ℝ :=
  if e ∣ n+(i+1) then r^(i+1) else 0

theorem ray_pos (r : ℝ) (e n i : ℕ) (hr : 0 < r) : 0 ≤ ray r e n i := by
  unfold ray; split <;> positivity

theorem ray_converges (r : ℝ) (e n : ℕ) (hr : 0 < r) (hr' : r < 1) :
    Summable (ray r e n) := by
  apply Summable.of_nonneg_of_le (fun i => ray_pos r e n i hr) _
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr.le hr'))
  intro i; unfold ray; split <;> simp [pow_nonneg hr.le]

theorem ray_sum (b e n : ℕ) (hb : 2 ≤ b) (he : 0 < e) :
    ∑' i, ray (b:ℝ)⁻¹ e n i = SparseLambert.kernel b e n := by
  let r := (b:ℝ)⁻¹
  obtain ⟨hr,hr',_⟩ := base b hb
  have hm := Nat.mod_lt n he
  let g := fun k : ℕ => e*(k+1)-n%e-1
  have hg : ∀ k, n%e+(g k+1) = e*(k+1) := by
    intro k
    have := Nat.le_mul_of_pos_right e (show 0 < k+1 by omega)
    unfold g;omega
  have hi : Function.Injective g := by
    intro k j h;apply Nat.succ.inj
    apply Nat.eq_of_mul_eq_mul_left he
    rw [← hg,← hg,h]
  have hmod : ∀ i, e ∣ n+(i+1) ↔ e ∣ n%e+(i+1) :=
    fun i => ((Nat.mod_modEq n e).symm.add_right (i+1)).dvd_iff (dvd_refl _)
  have hs : Function.support (ray r e n) ⊆ Set.range g := by
    intro i hi
    have hv : e ∣ n+(i+1) := by by_contra h;exact hi (ite_eq_right h)
    obtain ⟨k,hk⟩ := (hmod i).mp hv
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨k,by have := hg k;omega⟩
  have ht : ∀ k, ray r e n (g k) = (r^e)^k * r^e * b^(n%e) := by
    intro k
    have hd := (hmod (g k)).mpr (by rw [hg];exact dvd_mul_right ..)
    rw [ray,ite_eq_left hd,← pow_succ,← pow_mul,← hg,pow_add r (n%e)]
    change ((b:ℝ)⁻¹) ^ _ = ((b:ℝ)⁻¹) ^ _ * ((b:ℝ)⁻¹) ^ _ * _
    simp only [inv_pow]
    field_simp
  change ∑' i, ray r e n i = _
  rw [← hi.tsum_eq hs,funext ht,tsum_mul_right,tsum_mul_right,
    tsum_geometric_of_lt_one (pow_nonneg hr.le _) (pow_lt_one₀ hr.le (by linarith) he.ne'),
    SparseLambert.kernel]
  have h := SparseLambert.power b e hb he
  unfold r
  rw [inv_pow]
  field_simp

end PrimePowersLambert
