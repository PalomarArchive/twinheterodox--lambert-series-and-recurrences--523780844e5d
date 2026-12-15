module
public import MersenneShifts.Windows
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {x : ℝ} {A : Word} {L M C j n : ℕ}

open Classical in
def choices (x : ℝ) (A : Word) (j n : ℕ) :=
  (Ioc j n).filter (Eligible x A)

theorem mem_choices {i : ℕ} : i ∈ choices x A j n ↔ (j < i ∧ i ≤ n) ∧ Eligible x A i := by
  simp [choices]

/-- Section 8, with an explicit finite bound on the total number of
eligible positions. A label also records the interval of the switch. -/
theorem few (h : Scale j L C M) (hn : 2*n ≤ L) (ht : Trials x A j n L) :
    (choices x A j n).card ≤ M := by
  let W := j/(100*C)
  let J := fun q => j+W*q
  let S := choices x A j n
  let D := range (200*C*C) ×ˢ labels C
  have hx (i : S) : ∃ d : D, Window (J d.val.1) W L C M ∧ J d.val.1 ≤ i.val ∧
      i.val ≤ J d.val.1 + W ∧ Label x A (J d.val.1) L C M i.val d.val.2 := by
    obtain ⟨⟨hi,hi'⟩,he⟩ := mem_choices.mp i.property
    obtain ⟨q,hq,hw,hl,hr⟩ := h.bin hi.le (by omega)
    obtain ⟨code,hc,hh⟩ := encode hw ht hl hi hi' he
    exact ⟨⟨(q,code),mem_product.mpr ⟨mem_range.mpr hq,hc⟩⟩,hw,hl,hr,hh⟩
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro i k he
    have h1 := hf i
    have h2 := hf k
    rw [← he] at h2
    rcases lt_trichotomy i.val k.val with lt|eq|gt
    · exact (distinct h1.1 h1.2.1 h2.2.2.1 lt (mem_choices.mp k.property).2 h1.2.2.2 h2.2.2.2).elim
    · exact Subtype.ext eq
    · exact (distinct h1.1 h2.2.1 h1.2.2.1 gt (mem_choices.mp i.property).2 h2.2.2.2 h1.2.2.2).elim
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe,D,card_product,card_range] at hc
  exact hc.trans h.price

end MersenneShifts.Stages.Binary
