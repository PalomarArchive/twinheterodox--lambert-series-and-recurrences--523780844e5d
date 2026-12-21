module

public import FormPrimes.Power.Assembly

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Real Filter
open scoped Classical Topology

variable {a : ℕ → ℤ} {C b m J i u L H : ℕ}

def modest (u J H : ℕ) :=
  ∀ i, J < i → i ≤ H → ((u+i).divisors.card : ℝ) ≤ (5/4:ℝ)^i

theorem later (hl : u ≤ L) (hH : (L:ℝ)+H+4 ≤ (5/4:ℝ)^H)
    (h : modest u J H) (hi : J < i) :
    ((u+i).divisors.card : ℝ) ≤ (5/4:ℝ)^i := by
  rcases le_total i H with hh|hh
  · exact h i hi hh
  have hg : (L:ℝ)+i+4 ≤ (5/4:ℝ)^i := by
    clear hi
    induction i, hh using Nat.le_induction with
    | base => exact hH
    | succ k _ ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) k]
  have h1 : ((u+i).divisors.card:ℝ) ≤ ((L+i:ℕ):ℝ) :=
    Nat.cast_le.mpr ((Nat.card_divisors_le_self _).trans (Nat.add_le_add_right hl _))
  rw [Nat.cast_add] at h1
  linarith

theorem shrink (hb : 2 ≤ b) (hi : 4*m ≤ i) :
    (5/4:ℝ)^i / (b:ℝ)^i ≤ (4/5:ℝ)^i / (b:ℝ)^m := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := by linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_add,pow_add,pow_add]
  rw [mul_right_comm,mul_mul_mul_comm ((4/5:ℝ)^(4*m))]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have he : (8:ℝ) ≤ (b:ℝ)^3 := by exact_mod_cast (show 2^3 ≤ b^3 by gcongr)
    rw [pow_succ (b:ℝ) 3,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) _

theorem faded (C : ℕ) :
    ∀ᶠ J : ℕ in atTop, C*(4/5:ℝ)^J*(1-4/5)⁻¹ < 1/2 := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).const_mul (C:ℝ)).mul_const (1-4/5:ℝ)⁻¹
  rw [mul_zero,zero_mul] at ht
  exact ht.eventually (gt_mem_nhds (by norm_num))

theorem readable (ha : ∀ d, |a d| ≤ C) (hb : 2 ≤ b) (hw : AllWhole b (contribution a))
    (hm : 4*m ≤ J) (hl : u+J ≤ L) (hH : (L:ℝ)+H+4 ≤ (5/4:ℝ)^H)
    (h : modest u J H) (hf : C*(4/5:ℝ)^J*(1-4/5)⁻¹ < 1/2) :
    Readable a b L J m u := by
  obtain ⟨k,hk⟩ := hw u
  refine ⟨hl,k,?_⟩
  let R : ℝ := 4/5
  have hp : 0 < (b:ℝ) := by positivity
  have hg := (hasSum_geometric_of_lt_one (by norm_num [R] : (0:ℝ) ≤ R) (by norm_num [R] : R < 1)).mul_left ((C:ℝ)*R^J/(b:ℝ)^m)
  have h2 := (hasSum_nat_add_iff' J (f:=fun j : ℕ => (contribution a (u+(j+1)):ℝ)/(b:ℝ)^(j+1)) (g:=(k:ℝ))).mpr hk
  refine lt_of_le_of_lt (b:=(C:ℝ)*R^J/(b:ℝ)^m*(1-R)⁻¹) (abs_le'.mpr ⟨?_,?_⟩) ?_
  · exact hasSum_le (fun i => (le_abs_self _).trans (estimate i)) h2 hg
  · exact hasSum_le (fun i => (neg_le_abs _).trans (estimate i)) h2.neg hg
  · dsimp [R]
    field_simp
    linarith
where
  estimate (i : ℕ) :
      |(contribution a (u+(i+J+1)):ℝ)/(b:ℝ)^(i+J+1)| ≤
      (C:ℝ)*(4/5:ℝ)^J/(b:ℝ)^m*(4/5:ℝ)^i := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (b:ℝ)^(i+J+1))]
    refine le_trans (div_le_div_of_nonneg_right ((digit_size ha _).trans
      (mul_le_mul_of_nonneg_left (later (by omega : u ≤ L) hH h (by omega)) (by positivity)))
      (by positivity)) ?_
    rw [mul_div_assoc,div_mul_eq_mul_div,mul_assoc,← pow_add,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((shrink hb (by omega : 4*m ≤ i+J+1)).trans ?_)
      (by positivity)
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)) (by positivity)

end PowerClasses
