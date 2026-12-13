module

public import LambertThree.Readback

@[expose] public section
noncomputable section
namespace LambertThree.Frame
open PrimePairs Finset
open scoped Classical

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {K H D Y M L Y' b Z y e : ℕ}
    {G bad : Finset ℕ} {E : Set ℕ}
    {T : (α × β) × γ → Finset ℕ} {s : Frame α β γ K H (modulusBase D G)}

theorem test (h : Rank E) (hg : primeSet G) (hG : G.card ≤ 2)
    (hm : Marks E G D Y Y' M L T bad)
    (hf : ∀ t, Disjoint (T t) s.forbidden) (hb : 2 ≤ b) (hH : K < H)
    (hZ : 0 < Z) (hM : M = b^(K+1)/(2*Z)) (hm' : 1 < M)
    (hbudget : budget H < (M:ℝ)/8)
    (hd : Fintype.card (Pos α β γ K H) ≤ D) (hd' : 0 < D) (hD : D^6+H ≤ 2^L)
    (hl : 2*L+3 ≤ H)
    (hy : K+1 ≤ y) (he : 4*y+1 ≤ 2^e) (hk : K + 6*e ≤ H)
    (hY : 0 < Y) (hy' : Y ≤ 2^y) (hy'' : (2^y)^2 ≤ Y')
    (hL : 2*(Fintype.card (Pos α β γ K H)*(2*(y+2))) ≤ 2^L)
    (hbad : 4*(Fintype.card (Pos α β γ K H)*bad.card) ≤ Y)
    (hsize : s.step * modulusBase D G * (Y^3)^(Fintype.card ((α × β) × γ)*(3*M)+bad.card) ≤ 2^y/2)
    (hloc : ∀ i, s.atPos i ≤ 2^y/2) (r : ℕ) (x : (α × β) × γ → Bool) :
    ∃ n, n ≡ r [MOD s.step] ∧ ∀ c a m, s.Fit n c a m →
      ∀ t, |late b Z K E (m t) - (if x t then 1/2 else 0)| < 1/4 := by
  obtain ⟨C,hc⟩ := choose_moduli hm hf
  have hw := (mod_bound hc hY).trans hsize
  obtain ⟨n,hn,hs⟩ := sampling hg hc hm hd hf y rfl (by omega : s.modulus C ≤ 2^y)
    (fun i => by have := hloc i;omega) hL hbad hy' r x
  refine ⟨n,hn,?_⟩
  intro c a m fit t
  let i : Pos α β γ K H := (t,⟨0,by omega⟩)
  have hc' := hs.bound fit i
  change m t + (K+1+0) ≤ (2^y)^2 at hc'
  refine readback h hb hH hy he hk (by omega) hZ hM hm' hbudget (x t) ?_ ?_
  · intro hx
    obtain ⟨h1,h2⟩ := hs.signal fit hg hc h hm hy'' i rfl hx
    exact ⟨h1,h2.trans (Nat.le_add_right ..)⟩
  intro k ht hx
  let j : Pos α β γ K H := (t,⟨k,by omega⟩)
  have hu := hs.ordinary fit hg hc h hG hd' hD hl j hx
  rw [show k+K+1=K+1+k by omega]
  exact hu

end LambertThree.Frame
