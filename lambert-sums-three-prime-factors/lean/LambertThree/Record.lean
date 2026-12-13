module

public import LambertThree.Three

@[expose] public section
noncomputable section
namespace LambertThree
open Finset PrimePairs
open scoped Classical

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {b L K : ℕ} {E : Set ℕ}

abbrev Last (K : ℕ) (f : ℕ → α → ℕ) (g : ℕ → β → ℕ) (p : ℕ → γ → ℕ) :=
  Σ k : Fin K, Σ t : α × β, ↥(univ.image (p (g (f (k.val+1) t.1) t.2)))

abbrev Records (K : ℕ) (f : ℕ → α → ℕ) (g : ℕ → β → ℕ) (p : ℕ → γ → ℕ) :=
  (Slots K f g × γ) ⊕ Last K f g p

theorem threeLayers (hb : 2 ≤ b) (h : ∃ w : ℤ, (L:ℝ)*lambert b E = w) (hE : Rank E)
    (d : α → ℕ) (q : β → ℕ) (r : γ → ℕ)
    (f : ℕ → α → ℕ) (g : ℕ → β → ℕ) (p : ℕ → γ → ℕ)
    (hd : ∀ i, d i ≠ 0) (hq : ∀ j, q j ≠ 0) (hr : ∀ l, r l ≠ 0)
    (hdq : ∀ i j, (d i).Coprime (q j)) (hdr : ∀ i l, (d i).Coprime (r l))
    (hqr : ∀ j l, (q j).Coprime (r l))
    (small : (b^K)^Fintype.card (Records K f g p) < 2^Fintype.card ((α × β) × γ))
    (realize : ∀ x : (α × β) × γ → Bool,
      ∃ (m : (α × β) × γ → ℕ) (a : γ → β → ℕ) (c : γ → ℕ) (n : ℕ),
      (∀ i j l k, k < K →
        d i * (m ((i,j),l)+(k+1)) = a l j + f (k+1) i ∧
        q j * (d i * (m ((i,j),l)+(k+1))) = c l + g (f (k+1) i) j ∧
        r l * (q j * (d i * (m ((i,j),l)+(k+1)))) = n + p (g (f (k+1) i) j) l ∧
        (d i).Coprime (m ((i,j),l)+(k+1)) ∧ (q j).Coprime (m ((i,j),l)+(k+1)) ∧
        (r l).Coprime (m ((i,j),l)+(k+1))) ∧
      ∀ u, |late b L K E (m u) - (if x u then 1/2 else 0)| < 1/4) : False := by
  choose m a c n fit using realize
  let modK := fun z => (⟨z % b^K,Nat.mod_lt _ (by positivity)⟩ : Fin (b^K))
  let record := fun x => (fun s : Records K f g p =>
    match s with
    | .inl (.inl ⟨_,j,t⟩,l) => modK (count E (a x l j+t.val))
    | .inl (.inr ⟨_,i,t⟩,l) => modK (count (touch E (d i)) (c x l+t.val))
    | .inr ⟨_,(i,j),t⟩ => modK (count (touch2 E (d i) (q j)) (n x+t.val)))
  apply collision hb h small m record _ (fun x => (fit x).2)
  rintro x y he ⟨⟨i,j⟩,l⟩ k hk
  have first : count E (a x l j + f (k+1) i) ≡ count E (a y l j + f (k+1) i) [MOD b^K] :=
    congrArg Fin.val (congrFun he (.inl (.inl ⟨⟨k,hk⟩,j,⟨_,mem_image_of_mem _ (mem_univ i)⟩⟩,l)))
  have second : count (touch E (d i)) (c x l + g (f (k+1) i) j) ≡
      count (touch E (d i)) (c y l + g (f (k+1) i) j) [MOD b^K] :=
    congrArg Fin.val (congrFun he (.inl (.inr ⟨⟨k,hk⟩,i,⟨_,mem_image_of_mem _ (mem_univ j)⟩⟩,l)))
  have third : count (touch2 E (d i) (q j)) (n x + p (g (f (k+1) i) j) l) ≡
      count (touch2 E (d i) (q j)) (n y + p (g (f (k+1) i) j) l) [MOD b^K] :=
    congrArg Fin.val (congrFun he (.inr ⟨⟨k,hk⟩,(i,j),⟨_,mem_image_of_mem _ (mem_univ l)⟩⟩))
  have eq (z) :
      count E (m z ((i,j),l)+(k+1)) + count (touch E (d i)) (c z l + g (f (k+1) i) j) +
        count (touch3 E (d i) (q j) (r l)) (r l*(q j*d i)) =
      count E (a z l j + f (k+1) i) +
        count (touch2 E (d i) (q j)) (n z+p (g (f (k+1) i) j) l) := by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (fit z).1 i j l k hk
    rw [← h1,← h2,← h3]
    exact threeDivisions hE (hd i) (hq j) (hr l) (by omega)
      (hdq i j) (hdr i l) (hqr j l) h4 h5 h6
  apply Nat.ModEq.add_right_cancel second
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl
    (count (touch3 E (d i) (q j) (r l)) (r l*(q j*d i))))
  rw [eq x,eq y]
  exact first.add third

end LambertThree
