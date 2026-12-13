module

public import PrimePairs.Sizes

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {E : Set ℕ} {K H S B b Z n L M R : ℕ}

theorem dense (h : Graph E) (hb : 2 ≤ b) (hZ : 0 < Z)
    (hz : ∃ w : ℤ, (Z:ℝ)*lambert b E = w)
    (hK : K < H) (hh : H ≤ S) (hn : n ≤ S) (hn' : K*K ≤ S)
    (hs : 8 ≤ S) (hS : S^40 ≤ 2^S)
    (hB : (H+1)^(K*K) ≤ B) (hbs : B ≤ S)
    (h1 : Fintype.card (First K K) ≤ S) (h2 : Fintype.card (Second K K B) ≤ S)
    (h12 : Fintype.card (First K K × Second K K B) ≤ S)
    (h3 : Fintype.card (Network.Pos (First K K) (Second K K B) K H) ≤ S)
    (hJ : 2*b*K^2*3^K < 4^K)
    (hM : M = b^(K+1)/(2*Z)) (hbig : (16*R+5)^2 < M) (hm : 2*M < 2^n) (hm' : 2*M ≤ S)
    (hbudget : budget H < (M:ℝ)/8) (hr : 16*(H+1) ≤ R) (hr' : 4*R ≤ S)
    (hD : S+H ≤ 2^L) (hl : 2*L+1 ≤ H) (hk : K+4*L ≤ H)
    (hL : ∀ j < n, 2*(S*(2*(bits S j+2))) ≤ 2^L)
    (hp : S^78 ≤ ((Iic (2^S)).filter (· ∈ E)).card) : False := by
  have hS' : 2 ≤ S := by omega
  have hm1 : 1 < M := lt_of_le_of_lt (by nlinarith) hbig
  obtain ⟨G,hg,hc,hi⟩ := center h ((needed_size hS' (by omega : M ≤ S) hn).trans hp)
  have hprime := (pool_primes _).sub hg
  have hbase := base_pos S hprime
  have hy0 : height S 0 = 2^S := by simp [height,level]
  rw [← hy0] at hi
  obtain ⟨j,hj,t,ht,Z',hz',hcard,hh',ht'⟩ := retest (height S) hc hm1 hm hi
  obtain ⟨hlev,hlev'⟩ := height_limits hS' j
  have hy : 0 < height S j := by unfold height;positivity
  have hy' : height S j ≤ height S (j+1) := hlev.trans (le_trans
    (by have hpos : 0 < 2^bits S j := by positivity
        exact Nat.le_self_pow (by decide : 2 ≠ 0) _) hlev')
  let s := assemble hK hB hbase
  obtain ⟨hf,hstep,hloc⟩ := geometry hs hK hh hn' hB hbs hg hc h1 h2 h3 hbase
  obtain ⟨T,bad,hmarks,hdis,hbad⟩ := mark_selection hc hprime (by omega : 0 < R) hbig
    hy' hz' ht hh' ht' s.forbidden (choose_size hS' hf h12 hm')
  have hbads := bad_size hS' hn h12 hr' (hbad.trans (Nat.add_le_add_right hcard _))
  have hu : 4*(Fintype.card (Network.Pos (First K K) (Second K K B) K H)*bad.card) ≤
      height S j := (times (unit (show 4 ≤ S by omega)) (times (unit h3) hbads)).trans
        (hS.trans (height_low hS' j))
  have hk' : K+1 ≤ bits S j := by
    have huv := Nat.pow_le_pow_right (by omega : 0 < S) (show 1 ≤ level j+50 by omega)
    rw [pow_one] at huv
    exact (show K+1 ≤ S by omega).trans huv
  have he : 4*bits S j ≤ 2^L := by
    have hx := hL j hj
    have hv := Nat.mul_le_mul_right (2*(bits S j+2)) (show 1 ≤ S by omega)
    omega
  apply obstruction hb hz h.omega hK hB hbase hJ
  exact Network.test h hprime hc hmarks hdis hb hK hZ hM hm1 hbudget h3 (by omega)
    hD hr hl hk' he hk hy hlev hlev' ((Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right _ h3)).trans (hL j hj)) hu (sample_size hS' hstep h12 hm' hbads j)
      (fun i => half hS' j ((hloc i).mono hS' (by omega)))

end PrimePairs
