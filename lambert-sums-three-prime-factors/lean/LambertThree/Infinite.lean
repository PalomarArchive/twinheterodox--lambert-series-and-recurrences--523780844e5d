module

public import LambertThree.Growth

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

theorem divergent {E : Set ℕ} (h : Rank E) {b Z : ℕ} (hb : 2 ≤ b) (hZ : 0 < Z)
    (hz : ∃ w : ℤ, (Z:ℝ)*lambert b E = w)
    (hd : ¬ Summable (E.indicator (fun j => (1:ℝ)/j))) : False := by
  obtain ⟨a,ha⟩ := compression_eventual b
  obtain ⟨t,ht⟩ := thresholds hb hZ
  obtain ⟨u,hu⟩ := PrimeProducts.polynomial_nat 40 165888
  obtain ⟨v,hv⟩ := PrimeProducts.polynomial_nat 58 1
  obtain ⟨K,hk,hp⟩ := crowded hd (256+2*b+a+t+u+v)
  have hk' : 256 ≤ K := by omega
  have h1 : 1 ≤ K := by omega
  let H := K^40
  let L := K^32
  let M := b^(K+1)/(2*Z)
  let B := (H+1)^(K*K)
  let C := B+Middle.width K B H
  have hl : K ≤ L := Nat.le_self_pow (by decide) K
  have hH : 256*L ≤ H := by
    refine (Nat.mul_le_mul_right L hk').trans ?_
    rw [mul_comm,← pow_succ]
    exact powers h1 (by decide)
  have hlen : 165888*H ≤ 2^K := hu K (by omega)
  have hhs : H+1 ≤ 2^K := by omega
  have hs := tower_big (by omega : 2 ≤ K)
  have hkS : K ≤ tower K := by omega
  have hw := room_all hk' hhs (rfl : B = _) (rfl : C = _)
  have hm : 3*M < 2^(K^2) := quotient_upper hk' (by omega) hZ
  have hn : 2^(K^2) ≤ tower K := Nat.pow_le_pow_right (by decide) (powers h1 (by decide))
  have hh : (tower K)^6+H ≤ 2^L := by
    have he : K^22*6+1 ≤ L := by
      have hx := Nat.mul_le_mul_left (K^22) hk'
      rw [← pow_succ] at hx
      have hy := hx.trans (powers h1 (by decide : 22+1 ≤ 32))
      have h22 : 0 < K^22 := pow_pos h1 _
      unfold L
      omega
    have h6 : tower K ≤ (tower K)^6 := Nat.le_self_pow (by decide) _
    refine (show (tower K)^6+H ≤ (tower K)^6*2 by omega).trans ?_
    unfold tower
    rw [← pow_mul,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) he
  obtain ⟨hb',hbudget⟩ := ht K (by omega)
  exact dense h hb hZ hz (by omega : K < H) (by have := hw.places;rw [← sq] at this;exact this)
    (by omega) (by simpa using hv _ (show v ≤ tower K by omega)) (le_refl B)
    (Nat.le_add_right ..) (Nat.le_add_left ..) hw (ha _ (by omega)) rfl hb' hm
    (hm.le.trans hn) hbudget (by change 165888*L ≤ tower K;omega) hh
    (by omega) (by omega) (bits_limit hk') hp

theorem bounded {E : Set ℕ} (h : Rank E) (hi : E.Infinite) {b : ℕ} (hb : 2 ≤ b) :
    Irrational (lambert b E) := by
  by_cases ht : Summable (E.indicator (fun j => (1:ℝ)/j))
  · exact sparse b E hb hi ht
  rintro ⟨q,hq⟩
  apply divergent h hb (Nat.pos_of_ne_zero q.den_ne_zero) _ ht
  refine ⟨q.num,?_⟩
  rw [← hq,Rat.cast_def]
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  field_simp

end LambertThree
