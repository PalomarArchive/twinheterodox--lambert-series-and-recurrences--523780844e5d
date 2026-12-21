module

public import RareRepeats.Place

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh
variable {X N A B i j r : ℕ}

def Fixed (A B r i j : ℕ) (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, Nat.Prime p ∧ 2^r < p ∧ p ≤ 4*2^r) ∧ P.card = 5 ∧
    ∀ Y ∈ Ico A (A+B), Group P Y i j

theorem Patch.locate (h : Patch N r X A B) (hi : Window N i) (hj : Window N j)
    (hij : Far N r i j) (hp : Plenty r) : ∃ P, Fixed A B r i j P := by
  have hn := h.pos
  have width := h.width hi hj hij
  unfold Window at hi hj
  have ip : 0 < i := by omega
  have jp : 0 < j := by omega
  have h1 : 2^r*j ≤ A+B+4 := by
    linarith only [Nat.mul_le_mul_left (2^r) hj.2,h.big,h.left,Nat.zero_le X,Nat.zero_le B]
  have h2 : A ≤ 4*2^r*i := by
    linarith only [Nat.mul_le_mul_left (2^r) hi.1,h.small,h.right,Nat.zero_le X,Nat.zero_le B]
  have hl : (2:ℝ)^r ≤ ((A+B+4:ℕ):ℝ)/j :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h1)
  have hu : (A:ℝ)/i ≤ 4*2^r :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h2)
  obtain ⟨P,hc,hs⟩ := hp _ _ hl hu width
  refine ⟨P,?_,hc,?_⟩
  · intro p h'
    obtain ⟨hp',h3,h4⟩ := hs p h'
    exact ⟨hp',by exact_mod_cast hl.trans_lt h3,by exact_mod_cast h4.trans hu⟩
  intro Y hY
  obtain ⟨h3,h4⟩ := mem_Ico.mp hY
  refine ⟨hc,?_⟩
  intro p h'
  obtain ⟨_,hx,hy⟩ := hs p h'
  have h5 : A+B+4 < p*j := by
    exact_mod_cast (div_lt_iff₀ (by positivity : (0:ℝ) < j)).mp hx
  have h6 : p*i ≤ A := by
    exact_mod_cast (le_div_iff₀ (by positivity : (0:ℝ) < i)).mp hy
  exact ⟨by omega,by omega⟩

end Trial
end RareRepeats
