module

public import RareRepeats.Near

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
variable {s : Finset ℕ} {N r K H : ℕ} {e : Bool} {α : ℝ}

theorem cover_count {u : Finset ℕ} {p : ℕ → ℕ → Prop} {b : ℕ → ℕ}
    (h : ∀ i ∈ s, ∃ t ∈ u, p t i)
    (hl : ∀ t ∈ u, (s.filter (p t)).card ≤ b t) : s.card ≤ ∑ t ∈ u, b t := by
  have he : s ⊆ u.biUnion (fun t => s.filter (p t)) := by
    intro i hi
    obtain ⟨t,ht,hp⟩ := h i hi
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hi,hp⟩⟩
  exact (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum hl))

def Chunk (N r : ℕ) (e : Bool) (α : ℝ) (i : ℕ) :=
  ∃ m, 2^r*N ≤ m ∧ m < 2^(r+1)*N ∧ ∃ f, Failed N i m e α f

theorem District.chunk (h : District H r N) (hs : Dim H)
    (sp : Spaced N K s) (a : ∀ i ∈ s, Chunk N r e α i) :
    s.card ≤ 20*(K/r^2+1) := by
  let M := 2^r*N
  let B := M/10+1
  let X (t : ℕ) := M+t*B
  have hn := h.pos
  have hm : 10 ≤ M := by
    have hh := h.grow.trans h.size
    have hr := Nat.one_le_pow 2 r (by have := h.hr;omega)
    have : N ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hb : 0 < B := Nat.succ_pos _
  have hc (i) (hi : i ∈ s) : ∃ t ∈ range 10, Bad N (X t) e α i := by
    obtain ⟨m,ml,mh,f,hf⟩ := a i hi
    rw [pow_succ,mul_right_comm] at mh
    change M*2 > m at mh
    change M ≤ m at ml
    have hh : m-M < 10*B := by unfold B;omega
    refine ⟨(m-M)/B,mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr hh),m,?_,?_,f,hf⟩
    · unfold X
      have := Nat.div_mul_le_self (m-M) B
      omega
    have hh' := Nat.lt_mul_div_succ (m-M) hb
    rw [mul_comm,add_mul,one_mul] at hh'
    have hB : 5*B ≤ M := by unfold B;omega
    unfold X
    omega
  have he (t) (ht : t ∈ range 10) :
      (s.filter (Bad N (X t) e α)).card ≤ 2*(K/r^2+1) := by
    have hu : X t ≤ 3*M := by
      have := Nat.mul_le_mul_right B (mem_range.mp ht).le
      have hB : 10*B ≤ 2*M := by unfold B;omega
      unfold X
      omega
    apply (sp.mono (filter_subset _ _)).two hn (by have := h.hr;omega : 0 < r)
    intro i hi j hj l hl
    exact h.exclude hs (show M ≤ X t from Nat.le_add_right ..) hu
      (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hl).2
  have hu := cover_count (p:=fun t => Bad N (X t) e α) (b:=fun _ => 2*(K/r^2+1)) hc he
  rw [sum_const,card_range,smul_eq_mul] at hu
  omega

end Trial
end RareRepeats
