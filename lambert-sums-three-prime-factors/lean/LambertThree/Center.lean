module

public import LambertThree.Supply

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

def needed (D M P : ℕ) := M+(D+1+P)*(M+(D+1+P)*(M+(D+1+P)*65))

variable {D Y M P : ℕ} {E : Set ℕ}

theorem center (h : Rank E) (hc : needed D M P ≤ ((Iic Y).filter (· ∈ E)).card) :
    ∃ G ⊆ pool Y, G.card ≤ 2 ∧ Rich E G (free D Y G) M (3*M) P := by
  have hs : (Iic Y).filter (· ∈ E) ⊆ family E Y ∅ := by
    intro m hm
    obtain ⟨hy,he⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨h.mem.mpr ⟨he,?_⟩,empty_subset _⟩
    intro p hp
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_of_dvd (h _ he).1 hd).trans (mem_Iic.mp hy)),pr⟩
  by_contra! hn
  obtain ⟨p,hp,_,h1⟩ := extend h (hn ∅ (empty_subset _) (by simp)) (hc.trans (card_le_card hs))
  have sp := insert_subset hp (empty_subset _)
  obtain ⟨q,hq,hq',h2⟩ := extend h (hn _ sp (by simp)) h1
  have sq := insert_subset hq sp
  obtain ⟨r,_,hr',h3⟩ := extend h (hn _ sq (by simpa using (card_insert_le q {p}))) h2
  let G : Finset ℕ := {r,q,p}
  have hG : G.card = 3 := by
    simp only [mem_insert,not_or,notMem_empty,not_false_eq_true,and_true] at hr' hq'
    simp [G,hr'.1,hr'.2,hq']
  have hu : family E Y G ⊆ edges E G := by
    intro m hm
    obtain ⟨he,hg⟩ := mem_filter.mp hm
    have hmE := (h.mem.mp he).1
    have hle : m.primeFactors.card ≤ G.card := (h.card hmE).trans_eq hG.symm
    exact h.mem.mpr ⟨hmE,(eq_of_subset_of_card_le hg hle).symm.subset⟩
  have hv : 65 ≤ (G.card+1)^3 := h3.trans ((card_le_card hu).trans (cost_bound E G))
  rw [hG] at hv
  norm_num at hv

end LambertThree
