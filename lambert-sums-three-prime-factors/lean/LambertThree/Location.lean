module

public import LambertThree.Geometry

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

variable {K H B C S : ℕ} {G : Finset ℕ}
    (p : Parameters K H B C (modulusBase S G)) (f : Width K H B C S)
    (hg : G ⊆ pool (2^S)) (hc : G.card ≤ 2)
include f hg hc

theorem rad_bound :
    Room S 25 p.limit ∧
      Room S 31 ((Box.radix p.pair.A p.pair.W C p.limit)^(K*K)) := by
  have hs := f.large
  have h : 2 ≤ S := by omega
  have ha := (geometry_first p f hg hc).1
  have hw := (geometry_second p f hg hc).1
  have ht := Room.small (show 16*C ≤ S by have := f.cells;omega)
  have hv := ha.mul ht h
  have hcap : Room S 24 (Box.cap p.pair.A p.pair.W C) :=
    hv.add (hw.mul (ht.add hv h) h) h
  have hl : Room S 25 p.limit := (Room.small f.depth).add hcap h
  have hr := (((Room.small h).add hcap h).add (hl.mul hcap h) h).add
    (hcap.mul (hl.add hcap h) h) h
  exact ⟨hl,(hr.mono h (by decide : _ ≤ 30)).power (unit f.places)⟩

theorem geometry :
    p.frame.forbidden.card ≤ S^50 ∧ Room S 50 (p.frame.step * modulusBase S G) ∧
      ∀ i, Room S 50 (p.frame.atPos i) := by
  have hs := f.large
  have h : 2 ≤ S := by omega
  have hU : K ≤ p.limit := p.less.le.trans (Nat.le_add_right ..)
  have hT : (shifts p.pair).card ≤ S^2 := by
    have hI : (Icc 1 H).card ≤ S := by rw [Nat.card_Icc,Nat.add_sub_cancel];exact f.depth
    rw [sq]
    exact (card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le.trans f.pair)).trans
      (Nat.mul_le_mul_right _ hI)
  obtain ⟨hl,hr⟩ := rad_bound p f hg hc
  have hm := (geometry_second p f hg hc).2
  have hbase := base_size hs hg hc
  have hu (i) : Room S 31 (p.frame.r.u i) := hr.down (Box.u_bound ..).le
  have hv (u) (hz : u ∈ shifts p.pair) : u ≤ p.limit := by
    obtain ⟨k,hk,hv⟩ := mem_biUnion.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact p.loc_max (mem_Icc.mp hk).2 j
  have hp (u) (hz : u ∈ shifts p.pair) (i) : Room S 31 (p.frame.r.proj u i) :=
    hr.down (Box.proj_bound hU (hv u hz) i).le
  have hw : Room S 37 p.frame.R := Room.stride h f.last hT
    ((hbase.mul hm h).mono h (by decide))
    (fun u hz => (hl.down (hv u hz)).mono h (by decide)) hu hp
  have hq := Room.modulus h f.last hw (fun i => (hu i).mono h (by decide))
  have hs' : Room S 42 p.frame.step := hm.mul hq h
  have hloc (i) : Room S 39 (p.frame.atPos i) := by
    have hh' := mem_shifts p.pair i.1.1 (show K+1+i.2.val ∈ Icc 1 H from
      mem_Icc.mpr ⟨by omega,by omega⟩)
    exact (hl.down (hv _ hh')).add (hw.mul (hp _ hh' i.1.2) h) h
  have hf := (hs'.mul (Room.gap hloc f.positions) h).mono h (by decide : _ ≤ 50)
  exact ⟨PrimeProducts.omega_bound _ _ (Nat.mul_pos p.frame.step_pos (gaps_pos _)) hf,
    (hs'.mul hbase h).mono h (by decide),fun i => (hloc i).mono h (by decide)⟩

end LambertThree
