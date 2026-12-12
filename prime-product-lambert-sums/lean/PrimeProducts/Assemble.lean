module

public import PrimeProducts.Budget

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open PrimePowersLambert

theorem window_exists (S : Finset Node) (c : Node) (hc : c ∈ S) (K J D H T L : ℕ)
    (hj : K < J) (hd : J < D) (hH : D ≤ H) (hh : 4 ≤ H) (hs : S.card ≤ H)
    (ht : T ≤ H) (hl : H^36 ≤ 2^L) (hK : K*L ≤ H)
    (hb : bounded K S) (hu : ∀ k, k ≤ J → (k=0 ∨ K < k) → uniqueDigits D k S) :
    ∃ m, Window S c K J (tower H 32) T L m := by
  have h₁ := hu 0 (by omega) (.inl rfl)
  have hf : Set.InjOn Prod.fst (S : Set Node) := by
    intro i hi j hj he
    exact h₁.2 hi hj (by simp [projection,he])
  have hf' : ∀ i ∈ S, i.1 < D := fun i hi => by simpa [projection] using (h₁.1 i hi).2
  have hv (e s : ℕ) (he : e ≤ 32) (hs' : s ≤ H^2) : s * (2*(H^e+2)) ≤ 2^L := by
    have hp : 4 ≤ H^2 := hh.trans (Nat.le_self_pow (by decide) _)
    have h₂ := Nat.pow_le_pow_right (by omega : 0 < H) he
    have h₃ := Nat.pow_le_pow_right (by omega : 0 < H) (by decide : 2 ≤ 32)
    apply le_trans _ hl
    rw [show 36 = 2+(2+32) by decide,pow_add,pow_add]
    exact Nat.mul_le_mul hs' (by nlinarith)
  obtain ⟨a,ha,ha',hm,hq⟩ := dilations S Prod.fst D H L (H^8) (tower H 8) hf hf'
    (by omega) rfl (cost _ _ _ hh hH hs)
    (hv _ _ (by decide) (hs.trans (Nat.le_self_pow (by decide) _)))
  have h : Frame S K J D a := ⟨hj,hd,ha,hm,hb,hu⟩
  refine sample_window (M:=H) h hc ?_ (tower H 10) T L (tower H 32) (H^32)
    (by unfold tower;positivity) ?_ rfl (cost_sample _ _ _ hh hs ht)
    (hv _ _ le_rfl (by rw [sq];exact Nat.mul_le_mul hs (by omega)))
  · intro i hi
    obtain ⟨_,h₁',h₂'⟩ := hq i hi
    exact ⟨h₁',(Nat.mul_le_mul_left K (by unfold den;omega)).trans hK⟩
  intro i hi
  have h₁' : den D a i ≤ tower H 9 := by
    apply le_trans (hq i hi).1
    rw [sq]
    exact (budget H 8 hh (by decide)).2.2.1
  have h₂' : J * den D a i ≤ tower H 10 :=
    (Nat.mul_le_mul ((show J ≤ H by omega).trans (budget H 9 hh (by decide)).1) h₁').trans
      (budget H 9 hh (by decide)).2.2.1
  have h₃ := h.shift_eq hi hj
  refine ⟨h₁'.trans (tower_step _ _ _ hh (by decide)),by omega,?_⟩
  intro k hk hk'
  have h₄ := h.shift_eq hi hk
  have h₅ := (Nat.mul_le_mul_right (den D a i) hk').trans h₂'
  omega

theorem design (g T : ℕ) (hg : 40 ≤ g) (hc : 10*(g^4+1) ≤ 2^g)
    (ht : T ≤ 2^(g^3)) (hK : 4*g*g^4 ≤ 2^(g^3)) :
    ∃ (S : Finset Node) (c : Node) (m : Node → ℕ), S.card = 12^g ∧ c ∈ S ∧
      bounded (4*g) S ∧ (∀ k, 0 < k → k ≤ 4*g → balanced k S) ∧
      Window S c (4*g) (g^4) (tower (2^(g^3)) 32) T (g^4) m := by
  let C := 10*(g^4+1)
  obtain ⟨S,hs,hb,_,ha,hu⟩ := configuration g (g^4) C (by omega) le_rfl
  obtain ⟨c,ht'⟩ := card_pos.mp (hs ▸ (by positivity : 0 < 12^g) : 0 < S.card)
  have hj : 4*g < g^4 := by
    have := Nat.pow_le_pow_right (by omega : 0 < g) (by decide : 2 ≤ 4)
    nlinarith
  have hd : g^4 < C^(2*g) := lt_of_lt_of_le (by unfold C;omega : g^4 < C)
    (Nat.le_self_pow (by omega) _)
  have hH : C^(2*g) ≤ 2^(g^3) := by
    apply le_trans (Nat.pow_le_pow_left hc _)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_left (g*g) (show 2 ≤ g by omega)]
  have h' : 4 ≤ 2^(g^3) := by omega
  have hs' : S.card ≤ 2^(g^3) := by
    rw [hs]
    apply le_trans (Nat.pow_le_pow_left (by decide : 12 ≤ 2^4) g)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_left g (show 4 ≤ g^2 by nlinarith)]
  have hl : (2^(g^3))^36 ≤ 2^(g^4) := by
    rw [← pow_mul,pow_succ g 3]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨m,hw⟩ := window_exists S c ht' _ _ _ _ T (g^4) hj hd hH h' hs' ht hl hK hb hu
  exact ⟨S,c,m,hs,ht',hb,ha,hw⟩

end PrimeProducts
