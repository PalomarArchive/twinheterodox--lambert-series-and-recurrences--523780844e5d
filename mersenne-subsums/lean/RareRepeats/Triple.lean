module

public import RareRepeats.Arc

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh

def Between (Y i j p : ℕ) := p*i < Y+4 ∧ Y+4 < p*j

structure Group (P : Finset ℕ) (Y i j : ℕ) : Prop where
  size : P.card = 5
  fit : ∀ p ∈ P, Between Y i j p

variable {P Q : Finset ℕ} {f : ℕ → ℕ} {N k m H Y V J i j l : ℕ} {e : Bool} {α : ℝ}

theorem Group.apart (g : Group P Y i j) (d : Group Q Y j l) : Disjoint P Q :=
  disjoint_left.mpr fun p hp hq => (g.fit p hp).2.not_ge (d.fit p hq).1.le

theorem Group.at_signal (g : Group P Y i j) (h : Failed N k m e α f)
    (hi : Window N i) (hj : Window N j) (hd : ∀ p ∈ P, p ∣ Y+4)
    (n : ℝ) (hw : (k ≤ i ∧ n = 0) ∨ (j ≤ k ∧ n = 5)) : signal P Y f = n := by
  unfold Window at hi hj
  have hl (p) (hp : p ∈ P) : i < (Y+4)/p ∧ (Y+4)/p < j := by
    have he := Nat.mul_div_cancel' (hd p hp)
    exact ⟨Nat.lt_of_mul_lt_mul_left (by rw [he]; exact (g.fit p hp).1),
      Nat.lt_of_mul_lt_mul_left (by rw [he]; exact (g.fit p hp).2)⟩
  rcases hw with ⟨hu,rfl⟩|⟨hu,rfl⟩
  · apply sum_eq_zero
    intro p hp
    obtain ⟨u,v⟩ := hl p hp
    rw [h.next _ (by omega) (by unfold start;omega),Nat.cast_zero]
  have he : signal P Y f = ∑ _p ∈ P, (1:ℝ) := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨u,v⟩ := hl p hp
    rw [h.first _ (by omega) (by omega),Nat.cast_one]
  simp [he,g.size]

def Bad (N X : ℕ) (e : Bool) (α : ℝ) (k : ℕ) :=
  ∃ m, X ≤ m ∧ 5*m ≤ 6*X ∧ ∃ f, Failed N k m e α f

variable {X : ℕ}

theorem Bad.window (h : Bad N X e α k) : Window N k := by
  obtain ⟨_,_,_,_,h⟩ := h
  exact h.window

theorem no_three (g : Group P Y i j) (d : Group Q Y j l)
    (hi : Bad N X e α i) (hj : Bad N X e α j) (hl : Bad N X e α l)
    (h : Pick H (P ∪ Q) Y V J) (hs : Dim H) (hj' : H ≤ J)
    (hu : H*(2*N) < Y) (hv : Y+H ≤ N*V)
    (hx : 6*X < 5*Y) (hy : Y+J ≤ 2*X) (hJ : 20000 ≤ J) (hu' : X ≤ 5*J) :
    False := by
  have ip := hi.window
  have jp := hj.window
  have lp := hl.window
  have set : Setup N H Y V (P ∪ Q) := by
    refine ⟨hu,hv,?_⟩
    intro p hp
    unfold Window at jp lp
    rcases mem_union.mp hp with h1|h1
    · exact (g.fit p h1).2.trans_le (Nat.mul_le_mul_left p (by omega))
    exact (d.fit p h1).2.trans_le (Nat.mul_le_mul_left p (by omega))
  have sig {k} (b : Bad N X e α k) (z t : ℝ)
      (h1 : (k ≤ i ∧ z = 0) ∨ (j ≤ k ∧ z = 5))
      (h2 : (k ≤ j ∧ t = 0) ∨ (l ≤ k ∧ t = 5)) :
      Arc (2^Y * (R N + α)) (z+t) := by
    obtain ⟨m,ml,mu,f,b⟩ := b
    have hp := g.at_signal b ip jp (fun p hp => h.factor (mem_union_left Q hp)) z h1
    have hq := d.at_signal b jp lp (fun p hp => h.factor (mem_union_right P hp)) t h2
    rw [← hp,← hq]
    unfold signal
    rw [← sum_union (g.apart d)]
    exact set.arc h b (by omega) hs hj' hJ (by omega) (by omega)
  have ij : i ≤ j := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by rw [g.size];decide)
    exact (Nat.lt_of_mul_lt_mul_left ((g.fit p hp).1.trans (g.fit p hp).2)).le
  have jl : j ≤ l := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < Q.card by rw [d.size];decide)
    exact (Nat.lt_of_mul_lt_mul_left ((d.fit p hp).1.trans (d.fit p hp).2)).le
  apply impossible (z:=2^Y * (R N + α))
  · simpa using sig hi 0 0 (by simp) (by simp [ij])
  · simpa using sig hj 5 0 (by simp) (by simp)
  · have hz := sig hl 5 5 (by simp [jl]) (by simp)
    norm_num at hz
    exact hz

end Trial
end RareRepeats
