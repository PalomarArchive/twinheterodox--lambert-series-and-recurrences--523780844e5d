module

public import RareRepeats.Addition

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path

def edge (h : ℕ) := 116*h/100

theorem edge_ge (h : ℕ) : h ≤ edge h := by unfold edge;omega

theorem edge_mono {h t : ℕ} (ht : h ≤ t) : edge h ≤ edge t := by unfold edge;omega

/-- First copies are fixed through h. Corrections can lead by at most sixteen percent. -/
structure State where
  h : ℕ
  a : ℕ → Bool
  b : ℕ → Bool

structure Plan where
  d : ℕ
  L : ℕ → Prop
  charge : ℕ → ℝ
  Full : Prop
  test : ℕ → ℕ → Bool → Prop

def take (g : ℕ → ℝ) (b : ℕ → Bool) (i : ℕ) : ℝ := if b i then g i else 0
def tab (g : ℕ → ℝ) (b : ℕ → Bool) (t : ℕ) := cost (take g b) 0 t

def rest (P : Plan) (x : ℝ) (s : State) :=
  x - partialSum s.a s.h - tab P.charge s.b (edge s.h)

def Valid (P : Plan) (x : ℝ) (s : State) :=
  Trial.ReadyFrom P.d P.L s.h ∧ Live s.h (rest P x s)

structure Move (P : Plan) (h : ℕ) (r : ℝ) where
  t : ℕ
  k : ℕ
  a : ℕ → Bool
  progress : h < t
  grows : Jump P.d (edge h) t
  mark : (k = 0 ∧ ¬ P.Full) ∨
    (120*h ≤ 100*k ∧ k ≤ edge t ∧ P.L k ∧ P.test k t (a k))
  live : Live t (r - cost (digit a) h t - P.charge k)

variable {P : Plan} {s : State} {x : ℝ} {h : ℕ} {r : ℝ}

def Move.put (m : Move P h r) (s' : State) : State :=
  ⟨m.t,fun i => if i ≤ s'.h then s'.a i else m.a i,
    fun i => if i ≤ edge s'.h then s'.b i else decide (i = m.k)⟩

theorem Move.after (m : Move P h r) (hh : 40 ≤ h) (hk : m.k ≠ 0) :
    edge h < m.k ∧ m.k ≤ edge m.t ∧ P.L m.k ∧ P.test m.k m.t (m.a m.k) := by
  rcases m.mark with hu | ⟨hu,hz⟩
  · exact False.elim (hk hu.1)
  exact ⟨by unfold edge;omega,hz⟩

theorem Move.total (m : Move P s.h r) (hh : 40 ≤ s.h) (hz : P.charge 0 = 0) :
    tab P.charge (m.put s).b (edge m.t) = tab P.charge s.b (edge s.h) + P.charge m.k := by
  unfold tab
  rw [cost_join _ (Nat.zero_le (edge s.h)) (edge_mono m.progress.le)]
  apply congrArg₂ (· + ·)
  · exact cost_congr fun i _ hi => by simp [put,take,hi]
  have eq : cost (take P.charge (m.put s).b) (edge s.h) (edge m.t) =
      cost (fun i => if i = m.k then P.charge i else 0) (edge s.h) (edge m.t) :=
    cost_congr fun i hi _ => by simp [put,take,not_le.mpr hi]
  rw [eq,cost,sum_ite_eq']
  by_cases hk : m.k = 0
  · simp [hk,hz]
  have h1 := m.after hh hk
  simp [mem_Ioc,h1.1,h1.2.1]

theorem Move.valid (m : Move P s.h (rest P x s)) (hs : Valid P x s) (hz : P.charge 0 = 0) :
    Valid P x (m.put s) := by
  refine ⟨hs.1.later m.progress.le,?_⟩
  have he : partialSum (m.put s).a m.t =
      partialSum s.a s.h + cost (digit m.a) s.h m.t := by
    rw [←cost_prefix,←cost_prefix]
    exact cost_merge s.a m.a (Nat.zero_le _) m.progress.le
  change Live m.t (x - partialSum (m.put s).a m.t - tab P.charge (m.put s).b (edge m.t))
  rw [he,m.total hs.1.1 hz]
  convert m.live using 1
  unfold rest
  ring

end Path
end RareRepeats
