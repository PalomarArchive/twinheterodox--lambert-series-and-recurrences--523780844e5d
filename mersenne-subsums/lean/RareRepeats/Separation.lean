module

public import RareRepeats.Spike
public import RareRepeats.Scale

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial.Early

variable {f g : Word} {N k l j j' L J E M p : ℕ} {e : Bool} {α : ℝ}

theorem head_eq (u : Failed N k j e α f) (v : Failed N l j' e α g)
    (a : J ≤ k) (b : J ≤ l) (t : ℕ) (ht : t < J) : f t = g t := by
  by_cases h : t ≤ N
  · rw [u.low _ h,v.low _ h]
  rw [u.first _ (by omega) (by omega),v.first _ (by omega) (by omega)]

theorem truncate (u : Failed N k j e α f) (v : Failed N l j' e α g)
    (a : J ≤ k) (b : J ≤ l) (h : 0 < J) (y : ℕ) :
    column f 1 L y - column g 1 L y = column f J L y - column g J L y := by
  rw [col_sub,col_sub]
  symm
  refine sum_subset (Icc_subset_Icc h le_rfl) fun t _ ht => ?_
  by_cases hv : t ≤ L
  · rw [mem_Icc] at ht
    rw [head_eq u v a b t (by omega),sub_self,ite_self]
  · rename_i he
    exact (hv (mem_Icc.mp he).2).elim

def carry (f g : Word) (L k l : ℕ) (e : Bool) (n : ℕ) :=
  whole f L k e n - whole g L l e n

theorem steps (u : Failed N k j e α f) (v : Failed N l j' e α g)
    (a : J ≤ k) (b : J ≤ l) (h : 0 < J) (ek : k ≤ E) (el : l ≤ E) :
    Step f g J L E (carry f g L k l e) := by
  intro n hn
  unfold carry
  rw [whole_step f L e (ek.trans hn),whole_step g L e (el.trans hn),
    ←truncate u v a b h]
  ring

theorem limit (u : Failed N k j e α f) (v : Failed N l j' e α g)
    (jl : j ≤ L) (jl' : j' ≤ L) (hm : 2*L+2 ≤ 2^M)
    (y : ℕ) (hk : k ≤ y) (hl : l ≤ y) (hj : y ≤ 2*j) (hj' : y ≤ 2*j') :
    |carry f g L k l e y| ≤ 2^M := by
  have t : (2:ℝ)*L+2 ≤ 2^M := by exact_mod_cast hm
  obtain ⟨a,b⟩ := u.center jl hk hj
  obtain ⟨c,d⟩ := v.center jl' hl hj'
  unfold carry
  have z : |(whole f L k e y : ℝ) - whole g L l e y| ≤ 2^M := by
    rw [abs_le]
    constructor <;> linarith
  exact_mod_cast z

theorem first_diff (u : Failed N k j e α f) (v : Failed N l j' e α g)
    (a : J ≤ k) (b : l ≤ E) (h : k+2 ≤ l) (he : E ≤ start N) :
    ∃ i, J ≤ i ∧ i ≤ E ∧ |(f i : ℤ) - g i| = 1 ∧ f (i+1) ≤ 1 ∧ g (i+1) ≤ 1 := by
  have hw := u.window
  unfold Window at hw
  have pn : N < k := by unfold start at he; omega
  cases e
  · refine ⟨k+1,by omega,by omega,?_,u.small _ (by omega),?_⟩
    · rw [u.next _ (by omega) (by omega),v.first _ (by omega) (by omega)]
      decide
    · by_cases e : k+1+1 = l
      · rw [e,v.mark]
        decide
      exact v.small _ e
  · refine ⟨k,a,by omega,?_,u.small _ (by omega),v.small _ (by omega)⟩
    rw [u.mark,v.first _ pn (by omega)]
    decide

end Trial.Early
end RareRepeats
