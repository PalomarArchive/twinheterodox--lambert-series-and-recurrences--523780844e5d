module

public import PrimeProducts.Isolation

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open Filter

theorem polynomial_small (k : ℕ) (A : ℝ) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → A * (m:ℝ)^k * r^m < 1 := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k hr hr').const_mul A
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  exact ⟨n,fun m hm => by rw [mul_assoc];exact hn m hm⟩

theorem polynomial_nat (k A : ℕ) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → A * m^k ≤ 2^m := by
  obtain ⟨n,hn⟩ := polynomial_small k A (1/2) (by norm_num) (by norm_num)
  refine ⟨n,?_⟩
  intro m hm
  have he := hn m hm
  rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul] at he
  exact_mod_cast he.le

theorem small_error (d b C : ℕ) (A : ℝ) (hb : 2 ≤ b) :
    ∃ n : ℕ, ∀ g T : ℕ, n ≤ g → (b:ℝ)^(4*g+1) = (b:ℝ)^(4*C+1) * (T:ℝ)^d →
      A * (12:ℝ)^g * ((g:ℝ)^4)^d < (T:ℝ)^d := by
  obtain ⟨n,hn⟩ := polynomial_small (4*d) (A * (b:ℝ)^(4*C+1)) (3/4) (by norm_num) (by norm_num)
  refine ⟨n,?_⟩
  intro g T hg ht
  have hh := hn g hg
  have h₁ : (3/4:ℝ)^g = 12^g / 2^(4*g) := by
    rw [pow_mul,← div_pow];norm_num
  rw [h₁,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,pow_mul] at hh
  have h₂ : (2:ℝ)^(4*g) ≤ (b:ℝ)^(4*g+1) :=
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb : (2:ℝ) ≤ b) _).trans
      (pow_le_pow_right₀ (by norm_cast;omega) (by omega))
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (b:ℝ)^(4*C+1))
  rw [← ht]
  exact (by convert hh using 1;ring : (b:ℝ)^(4*C+1)*(A * 12^g * ((g:ℝ)^4)^d) < 2^(4*g)).trans_le h₂

theorem parameters (d b C N : ℕ) (hb : 2 ≤ b) (hd : 2 ≤ d) :
    ∃ g T : ℕ, N ≤ g ∧ 40 ≤ g ∧ 2*d ≤ T ∧ g^4 ≤ T ∧ T ≤ 2^(g^3) ∧
      10*(g^4+1) ≤ 2^g ∧ 4*g*g^4 ≤ 2^(g^3) ∧ 4*g+1 ≤ (2^(g^3))^32 ∧
      4*g+2*((2+g^3*32)*d) ≤ g^4 ∧
      (b:ℝ)^(4*g+1) = (b:ℝ)^(4*C+1)*(T:ℝ)^d := by
  obtain ⟨n,hn⟩ := polynomial_nat 5 20
  obtain ⟨m,hm⟩ := polynomial_nat 4 ((d+C)^4)
  let r := N + 100*(d+1) + b + n + m
  let g := d*r+C
  let T := b^(4*r)
  have hr : 0 < r := by unfold r;omega
  have hr' : r ≤ g := by unfold g;nlinarith
  have hg : N ≤ g ∧ 40 ≤ g ∧ 100*(d+1) ≤ g ∧ b ≤ g ∧ n ≤ g ∧ m ≤ r := by
    unfold r at *
    omega
  obtain ⟨hN,hg,hD,hb',hn',hm'⟩ := hg
  have h₁ : g^4 ≤ T := by
    calc
      _ ≤ ((d+C)*r)^4 := Nat.pow_le_pow_left (by unfold g;nlinarith) _
      _ ≤ 2^r := by rw [mul_pow];exact hm r hm'
      _ ≤ _ := (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h₂ : T ≤ 2^(g^3) := by
    apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le (4*r))
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul hb' hr',Nat.mul_le_mul_left (g^2) (show 4 ≤ g by omega)]
  have h₃ := hn g hn'
  have h₄ := Nat.le_self_pow (by decide : 4 ≠ 0) g
  have h₅ : g^4 ≤ g^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₆ : 2^g ≤ 2^(g^3) := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
  refine ⟨g,T,hN,hg,by omega,h₁,h₂,by omega,?_,?_,?_,?_⟩
  · apply le_trans _ (h₃.trans h₆)
    nlinarith
  · exact le_trans (by omega : 4*g+1 ≤ 2^(g^3)) (Nat.le_self_pow (by decide) _)
  · have := Nat.le_self_pow (by decide : 3 ≠ 0) g
    nlinarith [Nat.mul_le_mul_right (g^3) hD]
  unfold T g
  rw [Nat.cast_pow,← pow_mul,← pow_add]
  congr 1; ring

end PrimeProducts
