module

public import SignedPairs.Stencil

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

structure Frame (g : ℕ) (I : Type) [Fintype I] where
  u : I → ℤ
  v : I → ℤ
  ε : I → ℤ
  c : I
  count : Fintype.card I = 12^g
  size : ∀ i, 0 ≤ u i ∧ u i < 64^g ∧ 0 ≤ v i ∧ v i ≤ 4*(g:ℤ)*u i ∧
    (ε i = 1 ∨ ε i = -1)
  distinct : Function.Injective u
  zero : u c = 0 ∧ v c = 0 ∧ ε c = 1
  limit : ∀ i j, u i < u j → v j - v i ≤ 4*(g:ℤ)*(u j - u i)
  crush : ∀ k : ℤ, 0 < k → k ≤ 4*(g:ℤ) → ∀ f : ℤ → ℤ,
    (∑ i, ε i*f (k*u i-v i)) = 0

namespace Frame

variable {g : ℕ} {I : Type} [Fintype I] (r : Frame g I)

def join (i : I × Cell) := 64*r.u i.1 + column i.2
def line (i : I × Cell) := 64*r.v i.1 + 4*(g:ℤ)*column i.2 + ordinate i.2

theorem step (i j : I × Cell) (h : r.join i < r.join j) :
    r.line j - r.line i ≤ 4*((g:ℤ)+1)*(r.join j - r.join i) := by
  have hi := cell_extent i.2
  have hj := cell_extent j.2
  unfold join at h
  unfold line join
  by_cases he : i.1 = j.1
  · rw [he] at h ⊢
    have hs := slope (i:=i.2) (j:=j.2) (by omega)
    linarith only [hs]
  have hl : r.u i.1 < r.u j.1 := by
    have hh : r.u i.1 ≠ r.u j.1 := fun eq => he (r.distinct eq)
    omega
  have hm := r.limit _ _ hl
  have hh : r.u i.1+1 ≤ r.u j.1 := hl
  linarith only [hm,hh,hi.1,hi.2.1,hi.2.2.1,hj.2.2.2.1]

def next : Frame (g+1) (I × Cell) where
  u := r.join
  v := r.line
  ε := fun i => r.ε i.1 * polarity i.2
  c := (r.c,false,0)
  count := by rw [pow_succ,Fintype.card_prod,r.count];simp [Cell]
  size := by
    rintro ⟨i,j⟩
    obtain ⟨a,b,c,d,e⟩ := r.size i
    obtain ⟨x,y,z,w,t⟩ := cell_extent j
    simp only [join,line,Nat.cast_succ,pow_succ]
    refine ⟨by omega, by omega, by positivity,?_,?_⟩
    · linarith only [a,d,w]
    rcases e with e|e <;> rcases t with t|t <;> simp [e,t]
  distinct := by
    rintro ⟨i,j⟩ ⟨a,b⟩ he
    simp only [join] at he
    have hj := cell_extent j
    have hb := cell_extent b
    exact Prod.ext (r.distinct (show r.u i = r.u a by omega))
      (columns (show column j = column b by omega))
  zero := by
    obtain ⟨h,g,t⟩ := r.zero
    simp [join,line,h,g,t,origin.1,origin.2.1,origin.2.2]
  limit := by simpa only [Nat.cast_succ] using r.step
  crush := by
    intro k hk hu f
    rw [Fintype.sum_prod_type]
    by_cases hh : k ≤ 4*(g:ℤ)
    · rw [sum_comm]
      apply sum_eq_zero
      intro j _
      convert r.crush k hk hh
        (fun z => polarity j * f (64*z+(k-4*g)*column j-ordinate j)) using 1
      apply sum_congr rfl
      intro i _
      simp only [join,line]
      ring_nf
    apply sum_eq_zero
    intro i _
    push_cast at hu
    convert cell_cancel (k-4*g) (by omega) (by omega)
      (fun z => r.ε i*f (64*(k*r.u i-r.v i)+z)) using 1
    apply sum_congr rfl
    intro j _
    simp only [join,line]
    ring_nf

theorem exists_frame (g : ℕ) : ∃ I : Type, ∃ h : Fintype I, Nonempty (@Frame g I h) := by
  induction g with
  | zero =>
    exact ⟨Unit,inferInstance,⟨⟨fun _ => 0,fun _ => 0,fun _ => 1,(),by simp,by simp,
      fun _ _ _ => Subsingleton.elim _ _,by simp,by simp,by intro k hk h; simp at h;omega⟩⟩⟩
  | succ g ih =>
    obtain ⟨I,h,⟨r⟩⟩ := ih
    exact ⟨I × Cell,inferInstance,⟨r.next⟩⟩

end Frame

end SignedPairs
