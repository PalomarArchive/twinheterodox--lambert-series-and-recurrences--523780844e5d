module

public import RareRepeats.Separation

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial.Early

structure Fit (J M p j : ℕ) : Prop where
  prime : p.Prime
  room : p*(J+M)+2*M+2*p+2 ≤ (p+1)*(J-M)
  after : j < p*J
  before : p*(J+M)+2*M+2*p ≤ 2*j

variable {f g : Word} {N k l j j' L J M p : ℕ} {e : Bool} {α : ℝ}

theorem distinguish (u : Failed N k j e α f) (v : Failed N l j' e α g)
    (a : J ≤ k) (b : l ≤ J+M) (h : k+2 ≤ l)
    (he : J+M ≤ start N) (hj : M ≤ J) (hm : 0 < M) (hl : 2*j ≤ L)
    (hl' : 2*j' ≤ L) (size : 2*L+2 ≤ 2^M) (x : Fit J M p j) (y : Fit J M p j')
    (bits : ∀ r, 2 ≤ r → r ≤ p → f (r*(J-M)+M-1) = g (r*(J-M)+M-1)) : False := by
  let c (n : ℕ) : ℤ := if J+M ≤ n then carry f g L k l e n else 0
  have st : Step f g J L (J+M) c := by
    intro n hn
    simp only [c,hn,hn.trans (Nat.le_succ _),↓reduceIte]
    exact steps u v a (by omega) (by omega) (by omega) b n hn
  obtain ⟨i,hi,hi',d,cu,cv⟩ := first_diff u v a b h he
  have o := x.before
  have o' := y.before
  have r := x.after
  have r' := y.after
  have ej := u.past
  apply records st u.cap v.cap (by omega) x.prime hm (by omega : J = J-M+M)
    (by omega) x.room (by omega) (fun m hh _ => u.small m (by omega))
    (fun m hh _ => v.small m (by omega)) bits _ _ hi hi' d cu cv
  · intro m _ h'
    unfold c
    split
    · exact limit u v (by omega) (by omega) size m (by omega) (by omega) (by omega) (by omega)
    · rw [abs_zero]; positivity
  · intro m hp _
    rw [u.high _ (by omega),v.high _ (by omega)]

theorem fit {C : ℕ} (hj : 0 < J) (ht : 3*J < 2*j) (ht' : j ≤ C*J)
    (small : 100*(C+1)*(M+1) ≤ J) :
    ∃ p, p ≤ 2*C ∧ Fit J M p j := by
  obtain ⟨p,hp,pc,h1,h2⟩ := choose_prime hj ht ht'
  have hh := Nat.mul_le_mul_right M pc
  rw [Nat.mul_assoc] at hh
  simp only [Nat.mul_assoc, Nat.add_mul, Nat.mul_add, Nat.mul_one] at small
  refine ⟨p,pc,hp,?_,by omega,?_⟩
  · rw [Nat.mul_add,Nat.add_mul p 1,one_mul,Nat.mul_sub_left_distrib]
    have hpj := Nat.mul_le_mul_left p (show M ≤ J by omega)
    omega
  · rw [Nat.mul_add]
    omega

end Trial.Early
end RareRepeats
