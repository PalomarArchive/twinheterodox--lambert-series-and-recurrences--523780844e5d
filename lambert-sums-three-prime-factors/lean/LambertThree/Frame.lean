module

public import LambertThree.Outer

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {K H M : ℕ}

def shifts (a : Network α β K H M) :=
  (Icc 1 H).biUnion (fun k => univ.image (a.loc k))

theorem mem_shifts (a : Network α β K H M) {k : ℕ} (t : α × β) (hk : k ∈ Icc 1 H) :
    a.loc k t ∈ shifts a := mem_biUnion.mpr ⟨k,hk,mem_image_of_mem _ (mem_univ _)⟩

structure Frame (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (K H M : ℕ) where
  pair : Network α β K H M
  r : ArrayData γ
  R : ℕ
  base_dvd : M ∣ R
  lift : pair.step ∣ R
  ready : r.Ready (shifts pair) R
  hi : ∀ k, K < k → k ≤ H → ∀ t, Function.Injective (r.proj (pair.loc k t))

namespace Frame
variable (s : Frame α β γ K H M)

def loc (k : ℕ) (u : (α × β) × γ) := s.r.shift s.R (s.pair.loc k u.1) u.2
def factor (u : (α × β) × γ) := s.r.den s.R u.2 * s.pair.factor u.1
def step := s.pair.step * s.r.modulus s.R

theorem step_pos : 0 < s.step := Nat.mul_pos s.pair.step_pos (s.r.mod_pos _)
theorem clean : s.step.Coprime M := s.pair.clean.mul_left
  (Nat.Coprime.of_dvd_right s.base_dvd (s.r.clean _))
theorem sep (l) : s.pair.step.Coprime (s.r.den s.R l) :=
  (Nat.Coprime.of_dvd_right s.lift (s.r.den_coprime _ _)).symm

theorem sep1 (i l) : (s.pair.d.den s.pair.A i).Coprime (s.r.den s.R l) :=
  Nat.Coprime.of_dvd_left ((s.pair.d.den_dvd _ _).trans (dvd_mul_right ..)) (s.sep l)

theorem sep2 (j l) : (s.pair.q.den s.pair.W j).Coprime (s.r.den s.R l) :=
  Nat.Coprime.of_dvd_left ((s.pair.q.den_dvd _ _).trans (dvd_mul_left ..)) (s.sep l)

theorem factor_dvd (u) : s.factor u ∣ s.step := by
  rw [factor,mul_comm]
  exact Nat.mul_dvd_mul (s.pair.factor_dvd _) (s.r.den_dvd ..)

theorem mod_base (k u) : s.loc k u ≡ k [MOD M] :=
  ((s.r.mod_step s.R (s.pair.loc k u.1) u.2).of_dvd s.base_dvd).trans (s.pair.mod_base ..)

theorem separate {k l : ℕ} (hk : K < k) (hh : k ≤ H) (hl : 0 < l) (hlh : l ≤ H)
    {u v : (α × β) × γ} (he : s.loc k u = s.loc l v) : k = l ∧ u = v := by
  have h₁ : k ∈ Icc 1 H := mem_Icc.mpr ⟨by omega,hh⟩
  have h₂ : l ∈ Icc 1 H := mem_Icc.mpr ⟨hl,hlh⟩
  obtain ⟨hshift,hq⟩ := s.ready.unique (mem_shifts _ u.1 h₁)
    (mem_shifts _ v.1 h₂) (s.hi k hk hh u.1) he
  obtain ⟨heq,hd⟩ := s.pair.separate hk hh hl hlh hshift
  exact ⟨heq,Prod.ext hd hq⟩

structure Fit (n : ℕ) (c : γ → ℕ) (a : γ → β → ℕ) (m : (α × β) × γ → ℕ) : Prop where
  first : ∀ l, s.pair.Fit (c l) (a l) (fun t => m (t,l))
  last : s.r.Starts s.R n c

theorem align : ∃ z, ∀ n, n ≡ z [MOD s.step] → ∃ c a m, s.Fit n c a m := by
  obtain ⟨x,hx⟩ := s.pair.align
  obtain ⟨y,hy⟩ := ArrayData.lift s.ready
  obtain ⟨z,hz,hzy⟩ := Nat.chineseRemainder (Nat.Coprime.of_dvd_right s.lift (s.r.clean _)).symm x y
  refine ⟨z,?_⟩
  intro n hn
  obtain ⟨c,hc⟩ := hy n ((Nat.ModEq.of_mul_left _ hn).trans hzy)
  have hx' := fun j => hx (c j) (((hc.residue j).of_dvd s.lift).trans
    ((Nat.ModEq.of_mul_right _ hn).trans hz))
  choose a m hm using hx'
  exact ⟨c,a,fun t => m t.2 t.1,⟨hm,hc⟩⟩

namespace Fit
variable {s} {n : ℕ} {c : γ → ℕ} {a : γ → β → ℕ} {m : (α × β) × γ → ℕ}
    (hf : s.Fit n c a m)
include hf

theorem eq (t : (α × β) × γ) (k : ℕ) :
    s.factor t * (m t+k) = n + s.loc k t := by
  rcases t with ⟨i,j⟩
  exact (Nat.mul_assoc _ _ _).trans ((congrArg (s.r.den s.R j * ·)
    ((hf.first j).eq i k)).trans (hf.last.factor j _))

theorem avoid (u : (α × β) × γ) {k : ℕ} (hk : K < k) (hh : k ≤ H) :
    s.step.Coprime (m u+k) := by
  rcases u with ⟨t,l⟩
  have hm : k ∈ Icc 1 H := mem_Icc.mpr ⟨by omega,hh⟩
  apply Nat.Coprime.mul_left
  · exact (hf.first l).avoid t hk hh
  have hv := hf.last.avoid s.ready l (mem_shifts _ t hm) (s.hi k hk hh t)
  rw [← (hf.first l).eq] at hv
  exact Nat.Coprime.of_dvd_right (dvd_mul_left ..) hv

theorem own (u : (α × β) × γ) {k : ℕ} (hk : k ∈ Icc 1 H) :
    (s.r.den s.R u.2).Coprime (m u+k) := by
  have hv := hf.last.own s.ready u.2 (mem_shifts _ u.1 hk)
  rw [← (hf.first u.2).eq] at hv
  exact Nat.Coprime.of_dvd_right (dvd_mul_left ..) hv

end Fit
end Frame
end LambertThree
