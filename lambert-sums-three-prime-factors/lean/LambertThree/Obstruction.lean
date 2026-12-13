module

public import LambertThree.Assembly

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

variable {K H B C M b L : ℕ} {E : Set ℕ}

theorem Parameters.feasible (h : Parameters K H B C M) (hj : 3*b*K^2*3^K < 4^K) :
    let s := h.frame
    (b^K)^Fintype.card (Records K (s.pair.d.shift s.pair.A) (s.pair.q.shift s.pair.W)
      (s.r.shift s.R)) < 2^Fintype.card (Row K B C) := by
  have hp : 0 < B := lt_of_lt_of_le (by positivity) h.first
  have hc := hp.trans_le h.big
  have : NeZero (4*B) := ⟨by positivity⟩
  have : NeZero (16*C) := ⟨by positivity⟩
  apply record_budget _ _ _ _ _ _ hj
  · exact fun _ he => Inner.early he _
  · intro k he i
    exact Middle.early he ((Inner.bound h.less (k:=k+1) (by have := h.less;omega) i).le.trans h.first) H _ _
  intro k he i j
  obtain ⟨e,he',x,hx,y,hy,hu⟩ := h.decompose (k:=k+1) (by have := h.less;omega) i j
  change 4^K*(univ.image (h.frame.r.shift h.frame.R (h.pair.loc (k+1) (i,j)))).card ≤ _
  rw [hu]
  exact Box.early he he' hx hy h.limit h.pair.A h.pair.W h.frame.R

theorem Frame.block {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (s : Frame α β γ K H M) (hK : K < H)
    (hsz : (b^K)^Fintype.card (Records K (s.pair.d.shift s.pair.A) (s.pair.q.shift s.pair.W)
      (s.r.shift s.R)) < 2^Fintype.card ((α × β) × γ))
    (hb : 2 ≤ b) (hE : Rank E) (h : ∃ w : ℤ, (L:ℝ)*lambert b E = w)
    (hs : ∀ z, ∀ x : (α × β) × γ → Bool, ∃ n, n ≡ z [MOD s.step] ∧
      ∀ c a m, s.Fit n c a m →
        ∀ t, |late b L K E (m t) - (if x t then 1/2 else 0)| < 1/4) : False := by
  obtain ⟨z,hz⟩ := s.align
  apply threeLayers hb h hE (s.pair.d.den s.pair.A) (s.pair.q.den s.pair.W)
    (s.r.den s.R) (s.pair.d.shift s.pair.A) (s.pair.q.shift s.pair.W) (s.r.shift s.R)
    (fun i => (s.pair.d.pos _ i).ne') (fun j => (s.pair.q.pos _ j).ne')
    (fun l => (s.r.pos _ l).ne') s.pair.sep s.sep1 s.sep2 hsz
  intro x
  obtain ⟨n,hn,hx⟩ := hs z x
  obtain ⟨c,a,m,hm⟩ := hz n hn
  refine ⟨m,a,c,n,?_,hx c a m hm⟩
  intro i j l k hk
  have hmem : k+1 ∈ Icc 1 H := mem_Icc.mpr ⟨by omega,by have := hK;omega⟩
  obtain ⟨h1,h2,h3,h4⟩ := (hm.first l).early i j hmem
  refine ⟨h1,h2,?_,h3,h4,hm.own ((i,j),l) hmem⟩
  have ht := hm.eq ((i,j),l) (k+1)
  rw [Frame.factor,Network.factor,mul_assoc,mul_assoc] at ht
  exact ht

theorem obstruction (hp : Parameters K H B C M) (hj : 3*b*K^2*3^K < 4^K)
    (hb : 2 ≤ b) (hE : Rank E) (h : ∃ w : ℤ, (L:ℝ)*lambert b E = w)
    (hs : ∀ z, ∀ x : Row K B C → Bool, ∃ n, n ≡ z [MOD hp.frame.step] ∧
      ∀ c a m, hp.frame.Fit n c a m →
        ∀ t, |late b L K E (m t) - (if x t then 1/2 else 0)| < 1/4) : False :=
  hp.frame.block hp.less (hp.feasible hj) hb hE h hs

end LambertThree
