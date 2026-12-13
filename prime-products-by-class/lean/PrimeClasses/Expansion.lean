module

public import PrimeClasses.Counting
public import PrimePowersLambert.Independence

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
variable {ι : Type} [Fintype ι]

open scoped Classical
variable (C : ι → Set ℕ)

def piece (r : ℝ) (j : ι → ℕ) (i m : ℕ) : ℝ :=
  if m ∈ (i+1).divisors.filter (layer C j) then r^(i+1) else 0

def binomTerm (r : ℝ) (j : ι → ℕ) (i : ℕ) : ℝ :=
  (ways j (counts C (i+1)) : ℝ)*r^(i+1)

variable {C}

theorem row (sep : separated C) (r : ℝ) (j : ι → ℕ) (i : ℕ) :
    ∑' m, piece C r j i m = binomTerm C r j i := by
  let S := (i+1).divisors.filter (layer C j)
  rw [tsum_eq_sum (f:=piece C r j i) (s:=S) (fun m h => ite_eq_right h)]
  have he : ∀ m ∈ S, piece C r j i m = r^(i+1) := fun _ h => ite_eq_left h
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,binomTerm,show S.card = _ from coefficient sep (i+1) j (by omega)]

omit [Fintype ι] in
theorem col (C : ι → Set ℕ) (b : ℕ) (j : ι → ℕ) (m : ℕ) (hb : 2 ≤ b) :
    ∑' i, piece C (b:ℝ)⁻¹ j i m = if layer C j m then 1/((b:ℝ)^m-1) else 0 := by
  by_cases h : layer C j m
  · have hz := h.1.ne_zero
    have hm : ∀ i, piece C (b:ℝ)⁻¹ j i m = PrimePowersLambert.ray (b:ℝ)⁻¹ m 0 i := by
      intro i; simp [piece,PrimePowersLambert.ray,h,Nat.mem_divisors]
    rw [ite_eq_left h,tsum_congr hm,PrimePowersLambert.ray_sum b m 0 hb (by omega)]
    simp [SparseLambert.kernel]
  simp [piece,h]

theorem pieces (sep : separated C) (r : ℝ) (j : ι → ℕ) (hr : 0 < r) (hr' : r < 1) :
    Summable (Function.uncurry (piece C r j)) := by
  have hp : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry (piece C r j) p := by
    rintro ⟨i,m⟩
    simp only [Function.uncurry_apply_pair,piece]
    split <;> positivity
  apply (summable_prod_of_nonneg hp).mpr
  constructor
  · intro i
    apply summable_of_ne_finset_zero (s := (i+1).divisors.filter (layer C j))
    exact fun m h => ite_eq_right h
  have h := hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_eq_abs,abs_of_pos hr] : ‖r‖ < 1)
  apply Summable.of_nonneg_of_le (fun i => tsum_nonneg fun m => hp (i,m)) _
    ((summable_nat_add_iff 1).mpr h.summable)
  intro i
  simp only [Function.uncurry_apply_pair,row sep,binomTerm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← coefficient sep _ _ (by omega)]
  exact_mod_cast (card_filter_le _ _).trans (Nat.card_divisors_le_self _)

theorem convergence (sep : separated C) (b : ℕ) (j : ι → ℕ) (hb : 2 ≤ b) :
    Summable (fun m => if layer C j m then 1/((b:ℝ)^m-1) else 0) ∧
      Summable (binomTerm C (b:ℝ)⁻¹ j) := by
  obtain ⟨hr,hr',_⟩ := PrimePowersLambert.base b hb
  have h := pieces sep _ j hr (by linarith)
  exact ⟨h.prod_symm.prod.congr (fun m => col C b j m hb),h.prod.congr (row sep _ _)⟩

theorem expansion (sep : separated C) (b : ℕ) (j : ι → ℕ) (hb : 2 ≤ b) :
    products C b j = ∑' i, binomTerm C (b:ℝ)⁻¹ j i := by
  obtain ⟨hr,hr',_⟩ := PrimePowersLambert.base b hb
  have h := (pieces sep _ j hr (by linarith)).tsum_comm
  simp_rw [col C b j _ hb,row sep] at h
  exact h

end PrimeClasses
