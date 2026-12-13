module

public import PrimeClasses.Supply

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset PrimePowersLambert
open PrimeProducts (tower budget tower_step Node den off shift Frame)

variable {ι : Type} [Fintype ι] {C : ι → Set ℕ} {U : Finset ι} {D V M T : ℕ}

theorem design_array (s : Supply C U D V M) (sep : separated C) (hp : primesOnly C)
    (S : Finset Node) (c : Node) (hc : c ∈ S)
    (K J L B H : ℕ) (w u : ι → ℕ)
    (hb : bounded K S) (hu : ∀ k, k ≤ J → (k=0 ∨ K < k) → uniqueDigits B k S)
    (hj : K < J) (hd : J < D) (hB : (J+1)*B ≤ D)
    (hs : S.card+1 ≤ M) (hv : 4 ≤ V) (hD : D ≤ V) (hm : Fintype.card ι*M ≤ V)
    (hs' : S.card ≤ V) (hn : 4*(S.card*(J+1)*(Fintype.card ι*(M*M))) ≤ D)
    (hL : V^36 ≤ 2^L) (hK : K*L ≤ M)
    (hH : 0 < H) (hh : H ≤ D) (hl : H+J ≤ 2^L) (hl' : 2*L ≤ J) (ht : 2*L ≤ T)
    (hU : ∀ i, 0 < w i ↔ i ∈ U) (ht' : ∀ i, T^w i ≤ M) (hc' : counts C H = u) :
    ∃ m, Window C S c K J (tower V 32) m ∧ Tuned w u (counts C (m c+(K+1))) T := by
  have h₁ := hu 0 (by omega) (.inl rfl)
  have hf : Set.InjOn Prod.fst (S : Set Node) := by
    intro i hi j hji he
    exact h₁.2 hi hji (by simp [projection,he])
  have hf' : ∀ i ∈ S, i.1 < B := fun i hi => by simpa [projection] using (h₁.1 i hi).2
  obtain ⟨A,ha,ha',hA⟩ := s.cover
  obtain ⟨R,r,hR,hsize,hr,hcnt,hsize',hr',hc₁,hc₂⟩ := s.allocate sep hp S hs hv hm w hU ht'
  have h₀ := (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (S.card*(J+1)) ha')).trans hn
  have h₂ := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right A.card (Nat.le_mul_of_pos_right S.card
    (show 0 < J+1 by omega)))
  have hB' := (Nat.mul_le_mul_right B (by omega : 2 ≤ J+1)).trans hB
  obtain ⟨a,hpos,_,hres,hres',hq⟩ := dilations S B M L (V^8) (tower V 8) K R r hf hf'
    hB' rfl (tower_step V 8 32 hv (by decide)) ha (cost_start hv hD hs' hsize hsize')
    (cost_mean hv (hs'.trans (Nat.le_self_pow (by decide) _)) (by decide) hL) hK (h₂.trans h₀)
    hA hr' hc₁ hR hr hc₂
  have h : Frame S K J D a := by
    refine ⟨hj,hd,hpos,hres,hb,?_⟩
    intro k hk hk'
    obtain ⟨hb',hi⟩ := hu k hk hk'
    exact ⟨fun t ht => ⟨(hb' t ht).1,(hb' t ht).2.trans_le (by omega)⟩,hi⟩
  have hq' (i) (hi : i ∈ S) : den D a i ≤ tower V 10 ∧ off D i ≤ tower V 10 ∧
      ∀ k, K < k → k ≤ J → shift D a i k ≤ tower V 10 := by
    have h₁' : den D a i ≤ tower V 9 := by
      apply le_trans (hq i hi).1
      rw [sq]
      exact (budget V 8 hv (by decide)).2.2.1
    have h₂' : J * den D a i ≤ tower V 10 :=
      (Nat.mul_le_mul ((show J ≤ V by omega).trans (budget V 9 hv (by decide)).1) h₁').trans
        (budget V 9 hv (by decide)).2.2.1
    have h₃ := h.shift_eq hi hj
    refine ⟨h₁'.trans (tower_step _ _ _ hv (by decide)),by omega,?_⟩
    intro k hk hk'
    have h₄ := h.shift_eq hi hk
    have h₅ := (Nat.mul_le_mul_right (den D a i) hk').trans h₂'
    omega
  have hmarks : Marks S K J D a B R := ⟨h,hB,hu,hr,hres'⟩
  exact sample (M:=quota U M) sep hmarks hc (fun i hi => (hq i hi).2) hR hH hh hl hl' ht
    hU hcnt hc' ha h₀ hA (tower V 10) (V^32) (by unfold tower;positivity) hq' rfl
    (hD.trans (budget V 32 hv (by decide)).1)
    (cost_end hv hD hs' hsize (q:=den D a) (fun i hi => (hq' i hi).1))
    (cost_mean hv (by rw [sq];exact Nat.mul_le_mul hs' (by omega)) le_rfl hL)

end PrimeClasses
