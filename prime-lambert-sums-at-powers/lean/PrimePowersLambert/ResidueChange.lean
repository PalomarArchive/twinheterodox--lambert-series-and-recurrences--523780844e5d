module

public import PrimePowersLambert.Components

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

theorem component_period (D : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (n p : ℕ) (hd : D ∣ n) (hp : p ∣ n) :
    component r c n p = component r c 0 p := by
  apply tsum_congr;intro i
  have hv : p ∣ n+(i+1) ↔ p ∣ i+1 := Nat.dvd_add_right hp
  have he := hc.2.2.2 p (n+(i+1)) (i+1)
    (by simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right (i+1))
  simp [entry,Nat.mem_primeFactors,hv,he]

theorem approximation (D : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r < 1) (n p N : ℕ) :
    |component r c n p - ∑ i ∈ range N, entry r c n i p| ≤ J * r^(N+1) * (1-r)⁻¹ := by
  have hJ := hc.2.1
  have hs : Summable (fun i => entry r c n i p) := (entries _ _ _ _ hc hr hr' n).prod_symm.prod_factor p
  rw [component,← hs.sum_add_tsum_nat_add N,add_sub_cancel_left]
  have h₁ := (summable_nat_add_iff N).mpr hs
  have h₂ := (summable_geometric_of_lt_one hr.le hr').mul_left (J*r^(N+1))
  rw [← tsum_geometric_of_lt_one hr.le hr',← tsum_mul_left,← Real.norm_eq_abs]
  have hnorm : Summable (fun i => ‖entry r c n (i+N) p‖) := by
    simpa only [Real.norm_eq_abs] using h₁.abs
  apply (norm_tsum_le_tsum_norm hnorm).trans
  apply hnorm.tsum_le_tsum _ h₂
  intro i; rw [Real.norm_eq_abs]
  apply (entry_bound _ _ _ _ hc hr n (i+N) p).trans
  rw [mul_assoc,← pow_add,show N+1+i=i+N+1 by omega]
  apply mul_le_mul_of_nonneg_left _ hJ.le
  unfold ray;split <;> first | exact le_rfl | positivity

theorem switched (D : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (n p k : ℕ) (hd : D ∣ n) (hp : Nat.Prime p) (hk : 0 < k) (hk' : k < p)
    (hn : p ∣ n+k) :
    (∑ i ∈ range (p-1), entry r c n i p) = (c p k:ℝ)*r^k ∧
    (∑ i ∈ range (p-1), entry r c 0 i p) = 0 := by
  constructor
  · rw [sum_eq_single_of_mem (k-1) (mem_range.mpr (by omega))]
    · have he := hc.2.2.2 p (n+k) k (by simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right k)
      rw [entry,Nat.sub_add_cancel hk,ite_eq_left (Nat.mem_primeFactors.mpr ⟨hp,hn,by omega⟩),he]
    intro i hi hi'
    apply ite_eq_right;intro hm
    have h₁ := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors hm)
    have h₂ := Nat.modEq_zero_iff_dvd.mpr hn
    have h₃ : i+1 ≡ k [MOD p] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl n) (h₁.trans h₂.symm)
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by have := mem_range.mp hi;omega : i+1 < p),
      Nat.mod_eq_of_lt hk'] at h₃
    omega
  apply sum_eq_zero;intro i hi
  apply ite_eq_right;intro hm
  have h := Nat.le_of_dvd (by omega : 0 < 0+(i+1)) (Nat.dvd_of_mem_primeFactors hm)
  have := mem_range.mp hi;omega

end PrimePowersLambert
