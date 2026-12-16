module

public import SignedPairs.Supply

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords

variable {b C c d t T : ℕ} {f : ℕ → ℤ}

theorem difference_gain {u v : Bool} {m r y z : ℕ} (hu : Proper f C c d t T u m y)
    (hv : Proper f C c d t T v r z) (hne : u ≠ v) :
    (t:ℤ)^d ≤ 3*|contribution f (c*m) - contribution f (c*r)| ∧
      |contribution f (c*m) - contribution f (c*r)| ≤ C*(t:ℤ)^d := by
  have a := hu.2.2
  have e := hv.2.2
  cases u <;> cases v <;> simp only [Bool.false_eq_true,↓reduceIte] at a e
  · exact (hne rfl).elim
  · rw [a,mul_one,abs_sub_comm]
    exact e
  · rw [e,mul_one]
    exact a
  exact (hne rfl).elim

theorem obstruction (hb : 2 ≤ b) (hf : Supported f) (hm : Bounded f C)
    (hc : 0 < c) (hc' : #c.primeFactors ≤ 1) (hd : 0 < d)
    (hs : Supply f C c d) (hw : AllWhole b (contribution f)) : False := by
  obtain ⟨g,t,ht,hb',he⟩ := scales hb hd c C
  obtain ⟨T,hT⟩ := hs t ht
  have ha : ∀ u N, ∃ z r, Beyond N z ∧ Proper f C c d t T u z r := by
    intro u N
    cases u with
    | false =>
      refine ⟨1,0,by simp [Beyond],by simp,?_,by simp⟩
      rw [mul_one]
      exact mild_of_size hm _ _ _ ((Nat.mul_le_mul_right C hc').trans (by
        rw [one_mul]
        exact Nat.le_mul_of_pos_right C (pow_pos ht _)))
    | true =>
      obtain ⟨M,hM,hc,hl,hu,Y,hy⟩ := hT N
      exact ⟨M,Y,hM,hc,hy,by simpa using And.intro hl hu⟩
  obtain ⟨H,X,G,hG⟩ := plan b g c T hc
  have hd' := length_pos g (repeatCount b g)
  choose n M Y m htest hpos hproper using choose_tests hG hd' ha
  obtain ⟨u,v,i,hne,eq⟩ := G.collision hb hd' (enough b g) f n
  obtain ⟨l,r⟩ := difference_gain (hproper u i) (hproper v i) hne
  obtain ⟨z,hz⟩ := Grid.compare hG (htest u) (htest v) (hpos u) (hpos v)
    (fun j => (hproper u j).1) (fun j => (hproper v j).1) hf hm ht i
    (hproper u i).2.1 (hproper v i).2.1 hb hw eq
  exact distinguish ht hb' he l r hz

end SignedPairs
