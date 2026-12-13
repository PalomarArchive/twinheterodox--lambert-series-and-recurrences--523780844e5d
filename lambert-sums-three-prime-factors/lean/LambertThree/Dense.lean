module

public import LambertThree.Sizes

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

variable {E : Set ℕ} {K H S B C b Z n L M : ℕ}

theorem dense (h : Rank E) (hb : 2 ≤ b) (hZ : 0 < Z)
    (hz : ∃ w : ℤ, (Z:ℝ)*lambert b E = w)
    (hK : K < H) (hn : n ≤ S)
    (hs : 65 ≤ S) (hS : S^58 ≤ 2^S)
    (hB : (H+1)^(K*K) ≤ B) (hC : B ≤ C) (hw : Middle.width K B H ≤ C)
    (f : Width K H B C S) (hJ : 3*b*K^2*3^K < 4^K)
    (hM : M = b^(K+1)/(2*Z)) (hbig : (8192*L+64)^3 < M) (hm : 3*M < 2^n) (hm' : 3*M ≤ S)
    (hbudget : budget H < (M:ℝ)/8) (hr : 165888*L ≤ S)
    (hD : S^6+H ≤ 2^L) (hl : 2*L+3 ≤ H) (hk : K+6*L ≤ H)
    (hL : ∀ j < n, 2*(S*(2*(bits S j+2))) ≤ 2^L)
    (hp : S^172 ≤ ((Iic (2^S)).filter (· ∈ E)).card) : False := by
  have hS' : 2 ≤ S := by omega
  have hm1 : 27 < M := lt_of_le_of_lt (Nat.pow_le_pow_left (show 3 ≤ 8192*L+64 by omega) 3) hbig
  obtain ⟨G,hg,hc,hi⟩ := center h ((needed_size hs (by omega : M ≤ S) hn).trans hp)
  have hprime := (pool_primes _).sub hg
  let p : Parameters K H B C (modulusBase S G) := ⟨hK,hB,hC,hw,base3_pos S hprime⟩
  have hy0 : height S 0 = 2^S := by simp [height,level]
  rw [← hy0] at hi
  obtain ⟨j,hj,t,ht,Z',hz',hcard,hh',ht'⟩ := retest (height S) hc hm1 hm hi
  obtain ⟨hlev,hlev'⟩ := height_limits hS' j
  have hy : 0 < height S j := by unfold height;positivity
  have hy' : height S j ≤ height S (j+1) := hlev.trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hlev')
  obtain ⟨hf,hstep,hloc⟩ := geometry p f hg hc
  obtain ⟨T,bad,hmarks,hdis,hbad⟩ := mark_selection h hc hbig
    hy' hz' ht hh' ht' p.frame.forbidden (choose_size hS' hf f.total hm')
  have hbads := bad_size hS' hn f.total hr (hbad.trans (Nat.add_le_add_right hcard _))
  have hu := (times (unit (show 4 ≤ S by omega)) (times (unit f.positions) hbads)).trans
    (hS.trans (height_low hS' j))
  have hk' : K+1 ≤ bits S j := by
    have huv := Nat.pow_le_pow_right (by omega : 0 < S) (show 1 ≤ level j+80 by omega)
    rw [pow_one] at huv
    exact (show K+1 ≤ S from hK.trans_le f.depth).trans huv
  have he : 4*bits S j+1 ≤ 2^L := by
    have hx := hL j hj
    have hv := Nat.mul_le_mul_right (2*(bits S j+2)) (show 1 ≤ S by omega)
    omega
  apply obstruction p hJ hb h hz
  exact Frame.test h hprime hc hmarks hdis hb hK hZ hM (by omega) hbudget f.positions
    (by omega) hD hl hk' he hk hy hlev hlev' ((Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right _ f.positions)).trans (hL j hj)) hu
      (sample_size f.large hstep f.total hm' hbads j)
      (fun i => half hS' j ((hloc i).mono hS' (by omega)))

end LambertThree
