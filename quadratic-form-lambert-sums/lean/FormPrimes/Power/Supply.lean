module

public import FormPrimes.Power.DrawScale

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings
open Real
variable {s : Settings} {P S : Finset ℕ} {C ρ η B : ℝ}

def strength (s : Settings) := 4*s.n

structure Reserve (s : Settings) (C ρ B : ℝ) : Prop where
  high : ρ/2 ≤ 1
  base : 1 ≤ B
  remove : 2*(s.budget:ℝ) ≤ (ρ-ρ/2)*s.floor
  length : (s.budget:ℝ) ≤ s.floor
  cost : 2*C * (2*s.Z*(2*s.strength*s.marks)/s.floor)^(2*s.strength) ≤
    B/4 * (ρ/2)^(2*(2*s.strength))
  total : (s.marks:ℝ) + 2 * (s.marks+1) * (↑(s.strength*s.marks) : ℝ) * B < s.floor

theorem supply (H : LargeSieve C) (hc : 1 ≤ C) (h : s.Space)
    (g : s.Distribution C ρ η) (r : s.Reserve C ρ B)
    (hp : P ⊆ window s.Z) (hn : 2*s.floor ≤ (P.card:ℝ)) :
    ∃ S, s.Supply P S := by
  have hz := zero_lt_one.trans h.hz
  have ht := g.floor_pos
  have hc' := zero_lt_one.trans_le hc
  have hn' : s.floor ≤ (P.card:ℝ) := by linarith
  have he : 2*C * (2*s.Z*(2*s.strength*s.marks)/P.card)^(2*s.strength) ≤
      B/4 * (ρ/2)^(2*(2*s.strength)) := le_trans (by gcongr) r.cost
  obtain ⟨S,hs,hs',hm⟩ := H.marker (n:=s.n) hc hp h.z (half_pos g.rho)
    (show 4*s.n ≤ s.strength from le_rfl) r.base he (r.total.trans_le hn')
  refine ⟨S,hs,hs',?_⟩
  intro T hT hb
  have hp' := hT.trans sdiff_subset
  have hnT : s.floor ≤ (T.card:ℝ) := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr ((thin_down P T).trans
      (Nat.add_le_add_right hb _))
    rw [Nat.cast_add] at hx
    linarith [r.length]
  have hx : T.Nonempty := card_pos.mp (by exact_mod_cast ht.trans_le hnT)
  have hr := g.rho
  have hv := hm.thin (η:=ρ) r.high hp' hx (le_trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (by norm_num)) (r.remove.trans
      (mul_le_mul_of_nonneg_left hnT (by linarith))))
  have hm' : Marker T (grid S s.n) s.Z ρ := by
    intro x d hd hq hf hx
    have hG : 0 < s.strength := by unfold strength; have := h.exponent;omega
    exact hv x d hd hq hf (hx.trans (max_le_max (le_self_pow₀ h.hz.le hG.ne') le_rfl))
  have hu := fun p hh => cross hp hs s.n p (hT hh)
  have hw := hs.trans hp
  have : NeZero (grid S s.n) := ⟨(grid_pos hw _).ne'⟩
  have hg : (grid S s.n:ℝ) ≤ s.Z^s.height := by
    unfold height;rw [← hs'];exact grid_bound hw h.z _
  exact ⟨hnT,g.secondary.works H hc h g (hp'.trans hp) hnT hg hu hm',
    g.main.works H hc h g (hp'.trans hp) hnT hg hu hm'⟩

end Modular.Settings

end PowerClasses
