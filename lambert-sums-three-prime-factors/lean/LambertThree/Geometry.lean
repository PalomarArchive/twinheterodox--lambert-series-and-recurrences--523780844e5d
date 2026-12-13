module

public import LambertThree.Test

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

variable {K H B C S : ℕ} {G : Finset ℕ}

theorem base_size (hs : 8 ≤ S) (hg : G ⊆ pool (2^S)) (hc : G.card ≤ 2) :
    Room S 4 (modulusBase S G) := by
  have hf := ((Room.small (le_refl S)).power (m:=1) (by simp : S ≤ S^1)).down
    (Nat.factorial_le_pow S)
  have hb : Room S 2 (bigCenter S G) := by
    have hh : Room S 1 (2^S) := by simp [Room]
    exact Room.prod (fun p hp => hh.down (mem_Iic.mp (mem_filter.mp
      (hg (mem_filter.mp hp).1)).1)) (show _ ≤ S^1 by
        rw [pow_one];exact (card_filter_le ..).trans (hc.trans (by omega)))
  exact (hf.mul hb (by omega)).power (show 3 ≤ S^1 by rw [pow_one];omega)

structure Width (K H B C S : ℕ) : Prop where
  large : 8 ≤ S
  depth : H ≤ S
  places : K*K ≤ S
  cells : 16*C+1 ≤ S
  first : Fintype.card (First K K) ≤ S
  middle : Fintype.card (Second K K B) ≤ S
  pair : Fintype.card (First K K × Second K K B) ≤ S
  last : Fintype.card (Box.Third K C) ≤ S
  total : Fintype.card (Row K B C) ≤ S
  positions : Fintype.card (Frame.Pos (First K K) (Second K K B) (Box.Third K C) K H) ≤ S

variable (p : Parameters K H B C (modulusBase S G)) (f : Width K H B C S)
    (hg : G ⊆ pool (2^S)) (hc : G.card ≤ 2)
include f hg hc

theorem geometry_first :
    Room S 11 p.pair.A ∧ Room S 15 (p.pair.d.modulus p.pair.A) := by
  have hs := f.large
  have h : 2 ≤ S := by omega
  have hb := p.big.trans (show C ≤ S by have := f.cells;omega)
  have hT : (Icc 1 H).card ≤ S^2 := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact f.depth.trans (Nat.le_self_pow (by decide) _)
  have hu (i) : Room S 5 (p.pair.d.u i) :=
    (Room.small ((Inner.first_lt p.less i).le.trans (p.first.trans hb))).mono h (by decide)
  have hv (k) (hk : k ≤ H) (i) : Room S 5 (p.pair.d.proj k i) :=
    (Room.small ((Inner.bound p.less hk i).le.trans (p.first.trans hb))).mono h (by decide)
  have ha : Room S 11 p.pair.A := Room.stride h f.first hT
    ((base_size hs hg hc).mul (Room.small f.cells) h)
    (fun _ hk => (Room.small ((mem_Icc.mp hk).2.trans f.depth)).mono h (by decide))
    hu (fun k hk => hv k (mem_Icc.mp hk).2)
  exact ⟨ha,Room.modulus h f.first ha (fun i => (hu i).mono h (by decide))⟩

theorem geometry_second :
    Room S 22 p.pair.W ∧ Room S 27 p.pair.step := by
  have hs := f.large
  have h : 2 ≤ S := by omega
  have hC : C ≤ S := by have := f.cells;omega
  have hb := p.big.trans hC
  obtain ⟨ha,hm⟩ := geometry_first p f hg hc
  let U := nextShifts p.pair.d p.pair.A H
  have hu (u) (hu' : u ∈ U) : Room S 16 u ∧ ∀ i, Room S 16 (p.pair.q.proj u i) := by
    obtain ⟨k,hk,hv⟩ := mem_biUnion.mp hu'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    let e := (Inner.lines K K H).proj k j
    have hh := (mem_Icc.mp hk).2
    have he : e < B := (Inner.bound p.less hh j).trans_le p.first
    refine ⟨((Room.small (hh.trans f.depth)).add
      (ha.mul (Room.small (he.le.trans hb)) h) h).mono h (by decide),?_⟩
    intro i
    obtain ⟨hx,hy⟩ := Middle.bounds p.less hh he.le i
    change Room S 16 ((Middle.lines K H p.pair.A B).proj (k+p.pair.A*e) i)
    rw [Middle.repr]
    have ht := p.width.trans hC
    exact ((Room.small (hx.le.trans ht)).add
      (ha.mul (Room.small (hy.le.trans ht)) h) h).mono h (by decide)
  have hv (i) : Room S 16 (p.pair.q.u i) := (Room.small
    ((Middle.u_bound K H p.pair.A B i).le.trans (p.width.trans hC))).mono h (by decide)
  have hw : Room S 22 p.pair.W := Room.stride h f.middle
    (Room.size_shifts p.pair.d p.pair.A f.depth f.first)
    ((ha.mul (Room.small f.cells) h).mul hm h)
    (fun u h' => (hu u h').1) hv (fun u h' => (hu u h').2)
  have hq := Room.modulus h f.middle hw (fun i => (hv i).mono h (by decide))
  exact ⟨hw,hm.mul hq h⟩

end LambertThree
