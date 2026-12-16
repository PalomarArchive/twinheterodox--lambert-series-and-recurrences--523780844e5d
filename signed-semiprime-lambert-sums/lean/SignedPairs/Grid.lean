module

public import SignedPairs.Screens
public import PrimeWords.Starts

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords

variable {s K D L H : ℕ}

theorem stocks {I : Type} [Fintype I] [Nonempty I] {u : I → ℕ} (hi : Function.Injective u)
    (m : ℕ) (size : ∀ i, m + u i < D) (hd : 2*Fintype.card I ≤ D) :
    ∃ a, D.factorial*m < a ∧ a ≡ 1 [MOD D.factorial] ∧
      (∀ i j, i ≠ j → (den D a u i).Coprime (den D a u j)) ∧
      (∀ i, ∀ p ∈ (den D a u i).primeFactors, D < p) ∧
      #(univ.biUnion (fun i => (den D a u i).primeFactors)) ≤
        Fintype.card I*(20000*Fintype.card I) := by
  let v := fun i => m + u i
  have hv : Function.Injective v := fun _ _ h => hi (Nat.add_left_cancel h)
  obtain ⟨a,N,R,hn,h⟩ := pack (T:=fun _ : I => ∅) hv size hd
    (by simp) (by simp)
  have eq (i : I) : den D (a+D.factorial*m) u i = den D a v i := by
    unfold den v
    ring
  have hr (i : I) : (den D (a+D.factorial*m) u i).primeFactors = R i := by
    rw [eq,h.primes,empty_union]
  refine ⟨a+D.factorial*m,by have := h.pos;omega,(step_mod _ _ _).trans h.unit,?_,?_,?_⟩
  · intro i j hn'
    rw [eq,eq];exact h.apart i j hn'
  · intro i p hp
    rw [hr] at hp
    exact hn.trans_lt (h.high i p hp)
  refine (card_biUnion_le_card_mul _ _ _ ?_).trans (le_of_eq (by rw [card_univ]))
  intro i _
  rw [hr];exact h.cap i

def lengthD (g L : ℕ) := ((4*width g)^L)^(4*g)

theorem length_pos (g L : ℕ) : 0 < lengthD g L :=
  pow_pos (pow_pos (Nat.mul_pos (by decide) (width_pos g)) _) _

structure First (s K D L H : ℕ) where
  A : ArrayData s K H
  flat : ∀ i p, A.f i p = 0
  cap : #A.stock ≤ s*(20000*s)
  unit : A.a ≡ 1 [MOD A.D.factorial]
  window : Panel ((K+1)*A.a) A.topShift (Fin D)
  many : ∀ k, 0 < k → k ≤ K → ∀ i, window.small (A.shift k i) L

theorem first (g L H F : ℕ) (hh : 4*g < H) :
    ∃ U : First (12^g) (4*g) (lengthD g L) L H, F ≤ U.A.D := by
  let s := 12^g
  let K := 4*g
  have hs : 0 < s := by unfold s;positivity
  let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  obtain ⟨r,hp⟩ := narrow g H
  let m := 4*width g-1
  let B := F + 2*s + H + m + univ.sup r.u + univ.sup (r.proj H) + 1
  have top (k) (hk : k ≤ H) (i) : r.proj k i < B := by
    have hl : r.proj k i ≤ r.proj H i :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
    have hb := le_sup (f:=r.proj H) (mem_univ i)
    unfold B;omega
  have ub (i) : m + r.u i < B := by
    have := le_sup (f:=r.u) (mem_univ i)
    unfold B;omega
  obtain ⟨a,ha,unit,apart,large,cap⟩ := stocks r.inj m ub
    (by rw [Fintype.card_fin]; unfold B s;omega)
  let A : ArrayData (12^g) (4*g) H := ⟨r,B,a,fun _ _ => 0,hh,by unfold B;omega,
    top,by omega,apart,large,by simp⟩
  have hc : #A.stock ≤ (12^g)*(20000*(12^g)) := by
    rw [Fintype.card_fin] at cap; exact cap
  obtain ⟨w,hw⟩ := Panel.obtain_panel A.topShift (A:=B.factorial)
    (R:=width g) (a:=a) (by rw [mul_comm];exact ha) K L
  refine ⟨⟨A,by intros;rfl,hc,unit,w,?_⟩,show F ≤ B by unfold B;omega⟩
  intro k hk hk' i
  rw [A.shift_eq]
  exact hw k hk hk' _ (hp k hk' i)

end SignedPairs
