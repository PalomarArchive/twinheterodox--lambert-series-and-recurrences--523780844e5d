module

public import PrimePairs.Growth

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

theorem nonsparse {E : Set ℕ} (h : Graph E) {b Z : ℕ} (hb : 2 ≤ b) (hZ : 0 < Z)
    (hz : ∃ w : ℤ, (Z:ℝ)*lambert b E = w)
    (hd : ¬ Summable (E.indicator (fun j => (1:ℝ)/j))) : False := by
  obtain ⟨a,ha⟩ := compression_limit b
  obtain ⟨t,ht⟩ := quantitative hb hZ
  obtain ⟨u,hu⟩ := PrimeProducts.polynomial_nat 15 128
  obtain ⟨v,hv⟩ := PrimeProducts.polynomial_nat 40 1
  obtain ⟨K,hk,hp⟩ := populous hd (256+2*b+a+t+u+v)
  have hk' : 256 ≤ K := by omega
  have h1 : 1 ≤ K := by omega
  let H := K^15
  let R := 16*(H+1)
  let L := K^12
  let M := b^(K+1)/(2*Z)
  let B := (H+1)^(K*K)
  have hl : K ≤ L := Nat.le_self_pow (by decide) K
  have hL : K^2 ≤ L := powers h1 (by decide)
  have hH : 256*L ≤ H := by
    have hw := (Nat.mul_le_mul_right L hk').trans (by
      rw [mul_comm,← pow_succ]
      exact powers h1 (by decide) : K*L ≤ H)
    exact hw
  have hlen : 128*H ≤ 2^K := hu K (by omega)
  have hhs : H+1 ≤ 2^K := by omega
  have hs := scale_big (by omega : 2 ≤ K)
  have hss : 8 ≤ scale K := by omega
  have hkS : K ≤ scale K := by omega
  obtain ⟨hB,hf,hg,hc,hw⟩ := width hk' hhs (rfl : B = _)
  have hm : 2*M < 2^(K^2) := upper_M hk' (by omega) hZ
  have hn : 2^(K^2) ≤ scale K := Nat.pow_le_pow_right (by decide) (powers h1 (by decide))
  have hh : scale K+H ≤ 2^L := by
    have he : K^7+1 ≤ L := by
      have hw := Nat.mul_le_mul_left (K^7) (by omega : 2 ≤ K)
      rw [← pow_succ] at hw
      have hx := hw.trans (powers h1 (by decide : 7+1 ≤ 12))
      have h7 : 0 < K^7 := pow_pos h1 _
      unfold L
      omega
    exact (show scale K+H ≤ scale K*2 by omega).trans (by
      unfold scale
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) he)
  obtain ⟨hb',hbudget⟩ := ht K (by omega)
  exact dense h hb hZ hz (by omega : K < H) (by omega) (by omega : K^2 ≤ scale K)
    (by rw [← sq];omega) hss (by simpa using hv _ (show v ≤ scale K by omega)) (le_refl B)
    hB hf hg hc hw (ha _ (by omega)) rfl hb' hm (hm.le.trans hn) hbudget (le_refl R)
    (by change 4*(16*(H+1)) ≤ scale K;omega) hh (by omega) (by omega) (bits_bound hk') hp

theorem irrational {E : Set ℕ} (h : Graph E) (hi : E.Infinite) {b : ℕ} (hb : 2 ≤ b) :
    Irrational (lambert b E) := by
  by_cases ht : Summable (E.indicator (fun j => (1:ℝ)/j))
  · exact sparse b E hb hi ht
  rintro ⟨q,hq⟩
  apply nonsparse h hb (Nat.pos_of_ne_zero q.den_ne_zero) _ ht
  refine ⟨q.num,?_⟩
  rw [← hq,Rat.cast_def]
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  field_simp

end PrimePairs
