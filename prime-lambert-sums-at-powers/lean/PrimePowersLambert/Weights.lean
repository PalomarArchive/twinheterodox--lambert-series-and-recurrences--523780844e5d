module

public import PrimePowersLambert.Cutoff

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def weight (r : ℝ) (c : ℕ → ℕ → ℤ) (p : ℕ) (z : (ℕ × ℕ × ℤ) × ℕ) : ℝ :=
  z.1.2.2 * (c p z.2:ℝ) * r^z.2

def energy (g : ℕ) (S : Finset (ℕ × ℕ × ℤ)) (r : ℝ) (c : ℕ → ℕ → ℤ) (p : ℕ) :=
  ∑ z ∈ slots g S, weight r c p z ^ 2

def budget (r J : ℝ) (g : ℕ) : ℝ := (12:ℝ)^g*(12*g)*(J*r^(4*g))^2

theorem weight_bound (g D : ℕ) (S : Finset (ℕ × ℕ × ℤ)) (r J : ℝ) (c : ℕ → ℕ → ℤ)
    (hc : Regular D J c) (hr : 0 < r) (hr' : r ≤ 1)
    (hb : bounded (4*g) S) (p : ℕ) :
    ∀ z ∈ slots g S, |weight r c p z| ≤ J*r^(4*g) := by
  rintro ⟨i,k⟩ h
  simp only [slots,mem_product,mem_Ioc] at h
  have hh : |(i.2.2:ℝ)| = 1 := by exact_mod_cast (hb i h.1).2
  simp only [weight,abs_mul,hh,one_mul,abs_of_pos (pow_pos hr k)]
  exact mul_le_mul (hc.2.2.1 p k)
    (pow_le_pow_of_le_one hr.le hr' h.2.1.le) (by positivity) hc.2.1.le

theorem weight_zero (g : ℕ) (S : Finset (ℕ × ℕ × ℤ)) (r : ℝ) (c : ℕ → ℕ → ℤ)
    (hz : ∑ i ∈ S, i.2.2 = 0) (p : ℕ) :
    ∑ z ∈ slots g S, weight r c p z = 0 := by
  rw [slots,sum_product_right]
  apply sum_eq_zero
  intro k _
  simp only [weight,← sum_mul,← Int.cast_sum,hz,Int.cast_zero,zero_mul]

theorem energy_bounds (g D : ℕ) (S : Finset (ℕ × ℕ × ℤ)) (r J : ℝ) (c : ℕ → ℕ → ℤ)
    (hc : Regular D J c) (hr : 0 < r) (hr' : r ≤ 1) (hg : D ≤ g)
    (hb : bounded (4*g) S) (hs : S.card = 12^g) (p : ℕ) (hp : active c p) :
    r^(12*g) ≤ energy g S r c p ∧ energy g S r c p ≤ budget r J g := by
  have hd := hc.1
  constructor
  · obtain ⟨j,hj⟩ := hp.2
    let k := j%D+D*(4*g/D+1)
    have hl : 4*g < k := lt_of_lt_of_le (Nat.lt_mul_div_succ _ hd) (Nat.le_add_left ..)
    have hu : k ≤ 6*g := by
      unfold k;rw [Nat.mul_succ]
      have := Nat.mul_div_le (4*g) D
      have := Nat.mod_lt j hd
      omega
    have hn : c p k ≠ 0 := by
      have hm : k ≡ j [MOD D] := by unfold Nat.ModEq k;rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
      rwa [hc.2.2.2 p k j hm]
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by rw [hs];positivity)
    have h₁ : |(i.2.2:ℝ)| = 1 := by exact_mod_cast (hb i hi).2
    have h₂ : 1 ≤ |(c p k:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h₃ : (i,k) ∈ slots g S := mem_product.mpr ⟨hi,mem_Ioc.mpr ⟨hl,by dsimp;omega⟩⟩
    apply le_trans _ (single_le_sum (f := fun z => weight r c p z ^ 2)
      (fun _ _ => sq_nonneg _) h₃)
    rw [← sq_abs,show 12*g=6*g*2 by omega,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    simp only [weight,abs_mul,h₁,one_mul,abs_of_pos (pow_pos hr k)]
    exact (pow_le_pow_of_le_one hr.le hr' hu).trans (le_mul_of_one_le_left (by positivity) h₂)
  calc
    _ ≤ ∑ _z ∈ slots g S, (J*r^(4*g))^2 := by
      apply sum_le_sum
      intro z hz
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (weight_bound g D S r J c hc hr hr' hb p z hz) _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,slots,card_product,hs,Nat.card_Ioc,
        show 16*g-4*g = 12*g by omega,budget];push_cast;rfl

end PrimePowersLambert
