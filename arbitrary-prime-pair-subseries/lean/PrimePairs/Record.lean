module

public import PrimePairs.Collision

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

/-- One coordinate for each distinct early argument in each of the two layers. -/
abbrev Slots (K : ℕ) (f : ℕ → α → ℕ) (g : ℕ → β → ℕ) :=
  (Σ k : Fin K, β × ↥(univ.image (f (k.val+1)))) ⊕
  (Σ k : Fin K, Σ i : α, ↥(univ.image (g (f (k.val+1) i))))

theorem slots_bound {K A B : ℕ} {f : ℕ → α → ℕ} {g : ℕ → β → ℕ}
    (hf : ∀ k < K, (univ.image (f (k+1))).card ≤ A)
    (hg : ∀ k < K, ∀ i, (univ.image (g (f (k+1) i))).card ≤ B) :
    Fintype.card (Slots K f g) ≤ K * (Fintype.card β * A + Fintype.card α * B) := by
  simp only [Slots,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe]
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using
      (sum_le_card_nsmul univ _ (Fintype.card β * A)
        (fun k _ => Nat.mul_le_mul_left _ (hf k.val k.isLt)) :
          (∑ k : Fin K, Fintype.card β * (univ.image (f (k.val+1))).card) ≤ _)
  · apply le_trans (b := ∑ _k : Fin K, Fintype.card α * B)
    · apply sum_le_sum
      intro k _
      simpa only [card_univ,smul_eq_mul] using
        sum_le_card_nsmul univ (fun i => (univ.image (g (f (k.val+1) i))).card) B
          (fun i _ => hg k.val k.isLt i)
    simp

variable {b L K : ℕ} {E : Set ℕ}

/-- A pair of compression arrays turns one simultaneous realization per
bit vector into a contradiction. The two denominators need not be prime. -/
theorem twoLayers (hb : 2 ≤ b) (h : ∃ w : ℤ, (L:ℝ)*lambert b E = w)
    (hE : ∀ a ∈ E, a.primeFactors.card ≤ 2)
    (d : α → ℕ) (q : β → ℕ) (f : ℕ → α → ℕ) (g : ℕ → β → ℕ)
    (hd : ∀ i, d i ≠ 0) (hq : ∀ j, q j ≠ 0) (hdq : ∀ i j, (d i).Coprime (q j))
    (small : (b^K)^Fintype.card (Slots K f g) < 2^Fintype.card (α × β))
    (realize : ∀ x : α × β → Bool, ∃ (m : α × β → ℕ) (a : β → ℕ) (c : ℕ),
      (∀ i j k, k < K →
        d i * (m (i,j)+(k+1)) = a j + f (k+1) i ∧
        q j * (d i * (m (i,j)+(k+1))) = c + g (f (k+1) i) j ∧
        (d i).Coprime (m (i,j)+(k+1)) ∧ (q j).Coprime (m (i,j)+(k+1))) ∧
      ∀ u, |late b L K E (m u) - (if x u then 1/2 else 0)| < 1/4) : False := by
  choose m a c fit using realize
  let modK := fun n => (⟨n % b^K,Nat.mod_lt _ (by positivity)⟩ : Fin (b^K))
  let record := fun x => (fun s : Slots K f g =>
    match s with
    | .inl ⟨_,j,h⟩ => modK (count E (a x j+h.val))
    | .inr ⟨_,i,r⟩ => modK (count (touch E (d i)) (c x+r.val)))
  apply collision hb h small m record _ (fun x => (fit x).2)
  rintro x y he ⟨i,j⟩ k hk
  have first : count E (a x j + f (k+1) i) ≡ count E (a y j + f (k+1) i) [MOD b^K] :=
    congrArg Fin.val (congrFun he (.inl ⟨⟨k,hk⟩,j,⟨_,mem_image_of_mem _ (mem_univ i)⟩⟩))
  have second : count (touch E (d i)) (c x + g (f (k+1) i) j) ≡
      count (touch E (d i)) (c y + g (f (k+1) i) j) [MOD b^K] :=
    congrArg Fin.val (congrFun he (.inr ⟨⟨k,hk⟩,i,⟨_,mem_image_of_mem _ (mem_univ j)⟩⟩))
  have eq (z) :
      count E (m z (i,j)+(k+1)) + count (touch E (d i)) (c z + g (f (k+1) i) j) =
        count E (a z j + f (k+1) i) + count (touch (touch E (d i)) (q j)) (q j*d i) := by
    obtain ⟨h1,h2,h3,h4⟩ := (fit z).1 i j k hk
    rw [← h1,← h2]
    exact twoDivisions hE (hd i) (hq j) (by omega) (hdq i j) h3 h4
  apply Nat.ModEq.add_right_cancel second
  rw [eq x,eq y]
  exact first.add (Nat.ModEq.refl _)

end PrimePairs
