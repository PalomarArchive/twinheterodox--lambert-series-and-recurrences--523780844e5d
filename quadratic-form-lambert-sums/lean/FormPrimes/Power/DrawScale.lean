module

public import FormPrimes.Power.Paired

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings
open Real Draws
variable {s : Settings} {P S : Finset ℕ} {Q f k : ℕ} {C ρ η : ℝ}

/-- Numerical conditions for either number of draws, uniform over all
eligible lists and all marked grids. -/
structure DrawScale (s : Settings) (C ρ η : ℝ) (k f : ℕ) : Prop where
  level : 1 ≤ f
  draws : 8*f ≤ k
  saving : (s.Z^s.height+s.Z)^2*s.Z^s.height*ρ^k ≤ 1
  lifting : (s.Z^f)^2*s.Z^s.height*η^k ≤ 1
  cost : 2*C*(2*s.Z*(4*f)/s.floor)^4 ≤ fourth s.Z/2
  error : 2*k*((↑(f+s.height:ℕ):ℝ)/s.floor) ≤ η

def Bottom (s : Settings) :=
  (∃ ε : ℝ, 0 < ε ∧ ε*s.Z/log s.Z ≤ s.floor ∧
    4*(250000/ε+2)+24 ≤ s.B) ∨ 4*(fourth s.Z/2+2)+24 ≤ s.B

structure Distribution (s : Settings) (C ρ η : ℝ) : Prop where
  floor_pos : 0 < s.floor
  logarithm : 40000 ≤ log s.Z
  fourth_large : 2 ≤ fourth s.Z
  rho : 0 < ρ
  eta : 0 ≤ η
  bottom : s.Bottom
  main : s.DrawScale C ρ η s.k s.level
  secondary : s.DrawScale C ρ η s.w s.aux

theorem DrawScale.works [NeZero Q] (d : s.DrawScale C ρ η k f)
    (H : LargeSieve C) (hc : 1 ≤ C) (h : s.Space) (g : s.Distribution C ρ η)
    (hp : P ⊆ window s.Z) (hn : s.floor ≤ P.card) (hq : (Q:ℝ) ≤ s.Z^s.height)
    (hu : ∀ p ∈ P, Nat.Coprime p Q) (hm : Marker P Q s.Z ρ) :
    s.Works P Q k f := by
  have hz := zero_lt_one.trans h.hz
  have hr := g.rho
  have he := g.eta
  have ht := g.floor_pos
  have hc' := zero_lt_one.trans_le hc
  have np : P.Nonempty := card_pos.mp (by exact_mod_cast ht.trans_le hn)
  have w : Smooth P Q s.Z ρ η k f :=
    ⟨h.hz,d.level,d.draws,np,hp,hu,hr.le,he,hm,le_trans (by gcongr) d.saving,
      le_trans (by gcongr) d.lifting⟩
  have cost : 2*C*(2*s.Z*(4*f)/P.card)^4 ≤ fourth s.Z/2 :=
    le_trans (by gcongr) d.cost
  have low (I : Finset Tone)
      (hi : ∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ lowLimit s.Z) :
      ∑ x ∈ I, envelope P Q k η x ≤ s.B-24 := by
    rcases g.bottom with ⟨ε,hε,hm,hb⟩|hb
    · exact le_trans (w.small g.logarithm hε (hm.trans hn) hi) (le_sub_iff_add_le.mpr hb)
    have hx := (low_square h.hz).1
    have hy := (low_square h.hz).2
    have hv : lowLimit s.Z ≤ s.Z^1 := by rw [pow_one];nlinarith
    have hs := w.shell H hc cost (j:=1) (mem_Icc.mpr ⟨le_rfl,d.level⟩)
      (fun x h' => ⟨(hi x h').1,(hi x h').2.trans hv⟩)
    rw [pow_one] at hs
    exact hs.trans (le_sub_iff_add_le.mpr hb)
  intro x hx
  refine ⟨slice_size hm hu hx hr.le w.uniform,?_⟩
  have hK : s.Z^f*Q ≤ s.Z^(f+s.height) := by rw [pow_add];gcongr
  have he' : 2*k*((↑(f+s.height:ℕ):ℝ)/P.card) ≤ η := le_trans (by gcongr) d.error
  have q := w.law H hc cost g.fourth_large low hx hK he'
  rw [sub_add_cancel] at q
  exact ⟨q⟩

end Modular.Settings

end PowerClasses
