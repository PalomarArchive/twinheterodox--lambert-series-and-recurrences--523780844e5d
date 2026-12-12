module

public import PrimeProducts.Counting
public import PrimePowersLambert.Independence

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open scoped Classical

def piece (r : ℝ) (j i m : ℕ) : ℝ :=
  if m ∈ (i+1).divisors.filter (layer j) then r^(i+1) else 0

def binomTerm (r : ℝ) (j i : ℕ) : ℝ :=
  ((i+1).primeFactors.card.choose j : ℝ)*r^(i+1)

theorem row (r : ℝ) (j i : ℕ) :
    ∑' m, piece r j i m = binomTerm r j i := by
  let S := (i+1).divisors.filter (layer j)
  rw [tsum_eq_sum (f:=piece r j i) (s:=S) (fun m h => ite_eq_right h)]
  have he : ∀ m ∈ S, piece r j i m = r^(i+1) := fun _ h => ite_eq_left h
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,binomTerm,show S.card = _ from coefficient (i+1) j (by omega)]

theorem col (b j m : ℕ) (hb : 2 ≤ b) :
    ∑' i, piece (b:ℝ)⁻¹ j i m = if layer j m then 1/((b:ℝ)^m-1) else 0 := by
  by_cases h : layer j m
  · have hz := h.1.ne_zero
    have hm : ∀ i, piece (b:ℝ)⁻¹ j i m = PrimePowersLambert.ray (b:ℝ)⁻¹ m 0 i := by
      intro i; simp [piece,PrimePowersLambert.ray,h,Nat.mem_divisors]
    rw [ite_eq_left h,tsum_congr hm,PrimePowersLambert.ray_sum b m 0 hb (by omega)]
    simp [SparseLambert.kernel]
  simp [piece,h]

theorem pieces (r : ℝ) (j : ℕ) (hr : 0 < r) (hr' : r < 1) :
    Summable (Function.uncurry (piece r j)) := by
  have hp : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry (piece r j) p := by
    rintro ⟨i,m⟩
    simp only [Function.uncurry_apply_pair,piece]
    split <;> positivity
  apply (summable_prod_of_nonneg hp).mpr
  constructor
  · intro i
    apply summable_of_ne_finset_zero (s := (i+1).divisors.filter (layer j))
    exact fun m h => ite_eq_right h
  have h := hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_eq_abs,abs_of_pos hr] : ‖r‖ < 1)
  apply Summable.of_nonneg_of_le (fun i => tsum_nonneg fun m => hp (i,m)) _
    ((summable_nat_add_iff 1).mpr h.summable)
  intro i
  simp only [Function.uncurry_apply_pair,row,binomTerm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← coefficient _ _ (by omega)]
  exact_mod_cast (card_filter_le _ _).trans (Nat.card_divisors_le_self _)

theorem convergence (b j : ℕ) (hb : 2 ≤ b) :
    Summable (fun m => if layer j m then 1/((b:ℝ)^m-1) else 0) ∧
      Summable (binomTerm (b:ℝ)⁻¹ j) := by
  obtain ⟨hr,hr',_⟩ := PrimePowersLambert.base b hb
  have h := pieces _ j hr (by linarith)
  exact ⟨h.prod_symm.prod.congr (fun m => col b j m hb),h.prod.congr (row _ _)⟩

theorem expansion (b j : ℕ) (hb : 2 ≤ b) :
    products b j = ∑' i, binomTerm (b:ℝ)⁻¹ j i := by
  obtain ⟨hr,hr',_⟩ := PrimePowersLambert.base b hb
  have h := (pieces _ j hr (by linarith)).tsum_comm
  simp_rw [col b j _ hb,row] at h
  exact h

end PrimeProducts
