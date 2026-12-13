module

public import PrimePairs.Congruences

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β] {K H M : ℕ}

def nextShifts (d : ArrayData α) (A H : ℕ) :=
  (Icc 1 H).biUnion (fun k => univ.image (d.shift A k))

theorem shift_mem (d : ArrayData α) (A : ℕ) (i : α) {k : ℕ} (hk : k ∈ Icc 1 H) :
    d.shift A k i ∈ nextShifts d A H :=
  mem_biUnion.mpr ⟨k,hk,mem_image_of_mem _ (mem_univ _)⟩

structure Network (α β : Type) [Fintype α] [Fintype β] (K H M : ℕ) where
  d : ArrayData α
  q : ArrayData β
  A : ℕ
  W : ℕ
  dm : M ∣ A
  dw : A ∣ W
  lift : d.modulus A ∣ W
  inner : d.Ready (Icc 1 H) A
  outer : q.Ready (nextShifts d A H) W
  hi : ∀ k, K < k → k ≤ H → Function.Injective (d.proj k)
  ho : ∀ k, K < k → k ≤ H → ∀ i, Function.Injective (q.proj (d.shift A k i))

namespace Network
variable (s : Network α β K H M)

def loc (k : ℕ) (t : α × β) := s.q.shift s.W (s.d.shift s.A k t.1) t.2
def factor (t : α × β) := s.q.den s.W t.2 * s.d.den s.A t.1
def step := s.d.modulus s.A * s.q.modulus s.W

theorem factor_pos (t) : 0 < s.factor t := Nat.mul_pos (s.q.pos _ _) (s.d.pos _ _)
theorem step_pos : 0 < s.step := Nat.mul_pos (s.d.mod_pos _) (s.q.mod_pos _)
theorem clean : s.step.Coprime M := (Nat.Coprime.of_dvd_right s.dm (s.d.clean _)).mul_left
  (Nat.Coprime.of_dvd_right (s.dm.trans s.dw) (s.q.clean _))

theorem sep (i j) : (s.d.den s.A i).Coprime (s.q.den s.W j) :=
  (Nat.Coprime.of_dvd_right ((s.d.den_dvd _ i).trans s.lift) (s.q.den_coprime _ j)).symm

theorem factor_dvd (t) : s.factor t ∣ s.step := by
  rw [factor,mul_comm]
  exact Nat.mul_dvd_mul (s.d.den_dvd ..) (s.q.den_dvd ..)

theorem mod_base (k t) : s.loc k t ≡ k [MOD M] :=
  ((s.q.mod_step s.W (s.d.shift s.A k t.1) t.2).of_dvd (s.dm.trans s.dw)).trans
    ((s.d.mod_step s.A k t.1).of_dvd s.dm)

theorem separate {k l : ℕ} (hk : K < k) (hh : k ≤ H) (hl : 0 < l) (hlh : l ≤ H)
    {u v : α × β} (he : s.loc k u = s.loc l v) : k = l ∧ u = v := by
  have h₁ : k ∈ Icc 1 H := mem_Icc.mpr ⟨by omega,hh⟩
  have h₂ : l ∈ Icc 1 H := mem_Icc.mpr ⟨hl,hlh⟩
  obtain ⟨hshift,hq⟩ := s.outer.unique (shift_mem _ _ u.1 h₁)
    (shift_mem _ _ v.1 h₂) (s.ho k hk hh u.1) he
  obtain ⟨heq,hd⟩ := s.inner.unique h₁ h₂ (s.hi k hk hh) hshift
  exact ⟨heq,Prod.ext hd hq⟩

structure Fit (n : ℕ) (a : β → ℕ) (m : α × β → ℕ) : Prop where
  first : ∀ j, s.d.Starts s.A (a j) (fun i => m (i,j))
  second : s.q.Starts s.W n a

theorem align : ∃ r, ∀ n, n ≡ r [MOD s.step] → ∃ a m, s.Fit n a m := by
  obtain ⟨x,hx⟩ := ArrayData.lift s.inner
  obtain ⟨y,hy⟩ := ArrayData.lift s.outer
  obtain ⟨r,hr,hry⟩ := Nat.chineseRemainder (Nat.Coprime.of_dvd_right s.lift (s.q.clean _)).symm x y
  refine ⟨r,?_⟩
  intro n hn
  obtain ⟨a,ha⟩ := hy n ((Nat.ModEq.of_mul_left _ hn).trans hry)
  have hx' := fun j => hx (a j) (((ha.residue j).of_dvd s.lift).trans
    ((Nat.ModEq.of_mul_right _ hn).trans hr))
  choose m hm using hx'
  exact ⟨a,fun t => m t.2 t.1,⟨hm,ha⟩⟩

namespace Fit
variable {s} {n : ℕ} {a : β → ℕ} {m : α × β → ℕ} (hf : s.Fit n a m)
include hf

theorem eq (t : α × β) (k : ℕ) :
    s.factor t * (m t+k) = n + s.loc k t := by
  rcases t with ⟨i,j⟩
  exact (Nat.mul_assoc _ _ _).trans ((congrArg (s.q.den s.W j * ·)
    ((hf.first j).factor i k)).trans (hf.second.factor j _))

theorem avoid (t : α × β) {k : ℕ} (hk : K < k) (hh : k ≤ H) :
    s.step.Coprime (m t+k) := by
  rcases t with ⟨i,j⟩
  have hm : k ∈ Icc 1 H := mem_Icc.mpr ⟨by omega,hh⟩
  apply Nat.Coprime.mul_left
  · exact (hf.first j).avoid s.inner i hm (s.hi k hk hh)
  have hv := hf.second.avoid s.outer j (shift_mem _ _ i hm) (s.ho k hk hh i)
  rw [← (hf.first j).factor] at hv
  exact Nat.Coprime.of_dvd_right (dvd_mul_left ..) hv

theorem early (i j) {k : ℕ} (hk : k ∈ Icc 1 H) :
    s.d.den s.A i * (m (i,j)+k) = a j + s.d.shift s.A k i ∧
    s.q.den s.W j * (s.d.den s.A i * (m (i,j)+k)) = n + s.loc k (i,j) ∧
    (s.d.den s.A i).Coprime (m (i,j)+k) ∧ (s.q.den s.W j).Coprime (m (i,j)+k) := by
  refine ⟨(hf.first j).factor i k,?_,(hf.first j).own s.inner i hk,?_⟩
  · rw [← mul_assoc]
    exact hf.eq (i,j) k
  have ho := hf.second.own s.outer j (shift_mem _ _ i hk)
  rw [← (hf.first j).factor] at ho
  exact Nat.Coprime.of_dvd_right (dvd_mul_left ..) ho

end Fit

end Network
end PrimePairs
