module

public import PrimePairs.Readback

@[expose] public section
noncomputable section
namespace PrimePairs.Network
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β] {K H D Y M L R Y' b Z y e : ℕ}
    {G bad : Finset ℕ} {E : Set ℕ}
    {T : α × β → Finset ℕ} {s : Network α β K H (base D G)}

theorem test (h : Graph E) (hg : primeSet G) (hG : G.card ≤ 1)
    (hm : Marks E G D Y Y' M R T bad)
    (hf : ∀ t, Disjoint (T t) s.forbidden) (hb : 2 ≤ b) (hH : K < H)
    (hZ : 0 < Z) (hM : M = b^(K+1)/(2*Z)) (hm' : 1 < M)
    (hbudget : budget H < (M:ℝ)/8)
    (hd : Fintype.card (Pos α β K H) ≤ D) (hd' : 0 < D) (hD : D+H ≤ 2^L)
    (hr : 16*(H+1) ≤ R) (hl : 2*L+1 ≤ H)
    (hy : K+1 ≤ y) (he : 4*y ≤ 2^e) (hk : K + 4*e ≤ H)
    (hY : 0 < Y) (hy' : Y ≤ 2^y) (hy'' : (2^y)^2 ≤ Y')
    (hL : 2*(Fintype.card (Pos α β K H)*(2*(y+2))) ≤ 2^L)
    (hbad : 4*(Fintype.card (Pos α β K H)*bad.card) ≤ Y)
    (hsize : s.step * base D G * Y^(Fintype.card (α × β)*(2*M)+bad.card) ≤ 2^y/2)
    (hloc : ∀ i, s.atPos i ≤ 2^y/2) (r : ℕ) (x : α × β → Bool) :
    ∃ n, n ≡ r [MOD s.step] ∧ ∀ a m, s.Fit n a m →
      ∀ t, |late b Z K E (m t) - (if x t then 1/2 else 0)| < 1/4 := by
  obtain ⟨C,hc⟩ := choose_moduli hm hf
  have hw := (mod_bound hc hY).trans hsize
  obtain ⟨n,hn,hs⟩ := sampling hg hc hm hd hf y rfl (by omega : s.modulus C ≤ 2^y)
    (fun i => by have := hloc i;omega) hL hbad hy' r x
  refine ⟨n,hn,?_⟩
  intro a m fit t
  let i : Pos α β K H := (t,⟨0,by omega⟩)
  have hc' := hs.bound fit i
  change m t + (K+1+0) ≤ (2^y)^2 at hc'
  refine readback h hb hH hy he hk (by omega) hZ hM hm' hbudget (x t) ?_ ?_
  · exact fun hx => hs.signal fit hg hc h hm hr hy'' (by omega) i rfl hx
  intro k ht hx
  let j : Pos α β K H := (t,⟨k,by omega⟩)
  have hu := hs.ordinary fit hg hc h hG hd' hD hl j hx
  rw [show k+K+1=K+1+k by omega]
  exact hu

end PrimePairs.Network
