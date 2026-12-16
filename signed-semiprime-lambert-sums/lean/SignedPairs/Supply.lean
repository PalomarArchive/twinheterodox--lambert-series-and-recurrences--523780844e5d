module

public import SignedPairs.Small

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords

def Gain (f : ℕ → ℤ) (c M : ℕ) := contribution f (c*M)-contribution f c

def Supply (f : ℕ → ℤ) (C c d : ℕ) :=
  ∀ t : ℕ, 0 < t → ∃ T, ∀ N, ∃ M, Beyond N M ∧ #M.primeFactors ≤ T ∧
    (t:ℤ)^d ≤ 3*|Gain f c M| ∧ |Gain f c M| ≤ C*(t:ℤ)^d ∧
    ∃ Y, Mild f (c*M) Y (C*t^(d-1))

theorem allot {I : Type} [Fintype I] [DecidableEq I] (N : ℕ)
    (P : I → ℕ → ℕ → Prop) (h : ∀ i B, ∃ z r, Beyond B z ∧ P i z r) :
    ∃ M : I → ℕ, ∃ Y, (∀ i, Beyond N (M i) ∧ ∃ y ≤ Y, P i (M i) y) ∧
      ∀ i j, i ≠ j → (M i).Coprime (M j) := by
  suffices ∀ S : Finset I, ∃ M : I → ℕ, ∃ Y,
      (∀ i ∈ S, Beyond N (M i) ∧ ∃ y ≤ Y, P i (M i) y) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (M i).Coprime (M j) by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,Y,hm,ha⟩ := ih
    obtain ⟨z,r,hz,hr⟩ := h i (N+S.sup M)
    have hn (j) (hj : j ∈ S) : i ≠ j := fun e => hi (e.symm ▸ hj)
    have co (j) (hj : j ∈ S) : z.Coprime (M j) := by
      apply Nat.coprime_of_dvd'
      intro p hp hd hv
      have hh := hz.2 p (Nat.mem_primeFactors.mpr ⟨hp,hd,hz.1.ne'⟩)
      have := (Nat.le_of_dvd (hm _ hj).1.1 hv).trans (le_sup (f:=M) hj)
      omega
    let M' := Function.update M i z
    have h₁ : M' i = z := by simp [M']
    have h₂ (j) (hj : j ∈ S) : M' j = M j := Function.update_of_ne (hn j hj).symm _ _
    refine ⟨M',Y+r,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hjs
      · rw [h₁]; exact ⟨hz.weaken (by omega),r,by omega,hr⟩
      rw [h₂ _ hjs]
      obtain ⟨hh,y,hy,hw⟩ := hm j hjs
      exact ⟨hh,y,by omega,hw⟩
    intro j hj l hl ne
    rcases mem_insert.mp hj with rfl|hjs <;> rcases mem_insert.mp hl with rfl|hls
    · exact (ne rfl).elim
    · rw [h₁,h₂ _ hls]; exact co _ hls
    · rw [h₁,h₂ _ hjs]; exact (co _ hjs).symm
    rw [h₂ _ hjs,h₂ _ hls];exact ha _ hjs _ hls ne

variable {s K D L H X c T J t d C : ℕ} {G : Grid s K D L H} {f : ℕ → ℤ}

theorem plan (b g c T : ℕ) (hc : 0 < c) :
    ∃ H X, ∃ G : Grid (12^g) (4*g) (lengthD g (repeatCount b g)) (repeatCount b g) H,
      G.Budget c X T (exponent b g) := by
  let s := 12^g
  let D := lengthD g (repeatCount b g)
  let H := 4*g+1+s*(20000*s)+D*(20000*D)+D*T
  let X := 2*(D*s)*H+c^2
  obtain ⟨G,hG⟩ := arrange g (repeatCount b g) H X (by unfold H;omega)
  refine ⟨H,X,G,Nat.le_add_right ..,hG,hc,Nat.le_add_left ..,breadth b g,?_⟩
  exact (Nat.add_le_add_right G.limit _).trans (by unfold H D s;omega)

def Proper (f : ℕ → ℤ) (C c d t T : ℕ) (u : Bool) (M y : ℕ) :=
  #M.primeFactors ≤ T ∧ Mild f (c*M) y (C*t^(d-1)) ∧
    (if u then (t:ℤ)^d ≤ 3*|Gain f c M| ∧ |Gain f c M| ≤ C*(t:ℤ)^d else M=1)

theorem choose_tests (hb : G.Budget c X T J) (hd : 0 < D)
    (h : ∀ u N, ∃ z r, Beyond N z ∧ Proper f C c d t T u z r)
    (u : Fin D → Bool) :
    ∃ n M Y m, G.Test c X J Y M n m ∧ G.Place X M ∧
      ∀ i, Proper f C c d t T (u i) (M i) Y := by
  obtain ⟨M,Y,hm,ha⟩ := allot (G.scale X) (fun i => Proper f C c d t T (u i))
    (fun i => h (u i))
  have hp : G.Place X M := ⟨fun i => (hm i).1,ha,hb.cap⟩
  obtain ⟨n,m,hw⟩ := Grid.sample hb hp hd Y
  refine ⟨n,M,Y,m,hw,hp,fun i => ?_⟩
  obtain ⟨y,hy,hc,hl,hu⟩ := (hm i).2
  exact ⟨hc,fun p pr hv => hl p pr (hy.trans_lt hv),hu⟩

end SignedPairs
