module

public import PrimeClasses.Retest

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset Filter
open scoped Classical
open PrimeProducts (tower)
variable {ι : Type} {C : ι → Set ℕ}

def recip (P : Set ℕ) (p : ℕ) : ℝ := if p ∈ P then (p:ℝ)⁻¹ else 0

theorem recip_nn (P : Set ℕ) (p : ℕ) : 0 ≤ recip P p := by unfold recip;split <;> positivity

theorem step_size (g : ℕ) (hg : 1 ≤ g) :
    g ≤ wall g ∧ wall g ≤ wall (g+1) ∧ wall (g+1) ≤ tower (endpoint 1 g) 1 := by
  have he : g ≤ amount g := (Nat.le_self_pow (by decide : 2 ≠ 0) g).trans
    (Nat.lt_two_pow_self (n:=g^2)).le
  refine ⟨he.trans (Nat.le_self_pow (by decide) _),?_,?_⟩
  · unfold wall amount
    gcongr
    omega
  unfold wall amount tower endpoint scale
  rw [← pow_mul,pow_one,pow_one]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (Nat.lt_two_pow_self (n:=64*g^3)).le
  nlinarith [Nat.mul_le_mul_left (g^2) hg]

theorem block_mass (i : ι) (g : ℕ) (hg : 1 ≤ g)
    (h : (pool C (wall g) (tower (endpoint 1 g) 1) i).card ≤ amount g * amount g) :
    ∑ p ∈ Ioc (wall g) (wall (g+1)), recip (C i) p ≤ (1/2:ℝ)^g := by
  let F := pool C (wall g) (wall (g+1)) i
  have hf : F.card ≤ amount g * amount g :=
    (pool_mono _ _ _ (step_size g hg).2.2).trans h
  have hw : 0 < wall g := by unfold wall amount; positivity
  simp only [recip,← sum_filter]
  calc
    _ ≤ ∑ _p ∈ F, (wall g:ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp
      rw [← one_div,← one_div]
      exact (one_div_lt_one_div_of_lt (by exact_mod_cast hw)
        (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1)).le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,one_div,inv_pow,← one_div]
      rw [div_le_div_iff₀ (by exact_mod_cast hw : 0 < (wall g:ℝ)) (by positivity),one_mul]
      have h₂ : 2^g ≤ amount g := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
      have h₃ : F.card * 2^g ≤ wall g := by
        apply le_trans (Nat.mul_le_mul hf h₂)
        rw [← sq,← pow_succ]
        exact Nat.pow_le_pow_right (by unfold amount;positivity) (by decide)
      exact_mod_cast h₃

theorem thin_sum (i : ι)
    (h : ∀ᶠ g in atTop, (pool C (wall g) (tower (endpoint 1 g) 1) i).card ≤ amount g * amount g) :
    Summable (recip (C i)) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  let S := fun g => ∑ p ∈ Iic (wall g), recip (C i) p
  have hsum (g) (hg : n ≤ g) : S g + 2*(1/2:ℝ)^g ≤ S n + 2*(1/2:ℝ)^n := by
    induction g, hg using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      obtain ⟨hs,hk'⟩ := hn k hk
      have he : S (k+1) = S k + ∑ p ∈ Ioc (wall k) (wall (k+1)), recip (C i) p := by
        unfold S
        rw [← sum_union (Iic_disjoint_Ioc le_rfl),Iic_union_Ioc_eq_Iic (step_size k hk').2.1]
      rw [he,pow_succ]
      linarith [block_mass i k hk' hs]
  apply summable_of_sum_le (fun _ => recip_nn _ _) (c:=S n + 2*(1/2:ℝ)^n)
  intro F
  let g := n+F.sup id
  have hg : n ≤ g := Nat.le_add_right ..
  have hf : F ⊆ Iic (wall g) := by
    intro p hp
    have h₁ : p ≤ F.sup id := le_sup (f:=id) hp
    exact mem_Iic.mpr ((h₁.trans (Nat.le_add_left ..)).trans (step_size g (hn g hg).2).1)
  have h₁ : ∑ p ∈ F, recip (C i) p ≤ S g :=
    sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => recip_nn _ _)
  exact h₁.trans ((le_add_of_nonneg_right (by positivity)).trans (hsum g hg))

end PrimeClasses
