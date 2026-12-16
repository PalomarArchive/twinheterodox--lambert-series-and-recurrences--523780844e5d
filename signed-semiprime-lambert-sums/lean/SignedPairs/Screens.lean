module

public import SignedPairs.Panel

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

namespace Panel

variable {B H R A a K : ℕ}

def empty (B H : ℕ) : Panel B H Unit :=
  ⟨fun _ => 0,fun _ => 0,fun _ _ _ => Subsingleton.elim ..,
    fun _ _ _ _ _ _ => Subsingleton.elim ..⟩

def mirror (H : ℕ) (ha : (4*R-1)*A < a) {j : ℕ} (hj : j ≤ K) :
    Panel ((K+1)*a) H (Fin (4*R)) :=
  ⟨Fin.val,fun z => offset R A a j z,Fin.val_injective,
    fun _ hh _ => separated ha ((Nat.mul_le_mul_right _ (Nat.succ_le_succ hj)).trans hh)⟩

def Provides (B H D L : ℕ) (P : ℕ → Prop) :=
  ∃ I : Type, ∃ _ : Fintype I, ∃ r : Panel B H I,
    Fintype.card I = D ∧ ∀ h, P h → r.small h L

theorem empty_provides (B H L : ℕ) : Provides B H 1 L (fun _ => False) :=
  ⟨Unit,inferInstance,empty B H,by simp,fun _ h => h.elim⟩

theorem copies (H : ℕ) (ha : (4*R-1)*A < a) {j : ℕ} (hj : j ≤ K) (L : ℕ) :
    Provides ((K+1)*a) H ((4*R)^L) L (fun h => ∃ e < R, h = j*a+A*e) := by
  induction L with
  | zero =>
    exact ⟨Unit,inferInstance,empty _ _,by simp,fun h _ => trivial _ h⟩
  | succ L ih =>
    obtain ⟨I,hI,r,hr,hl⟩ := ih
    let s := mirror H ha hj
    refine ⟨I × Fin (4*R),inferInstance,r.join s,
      by rw [Fintype.card_prod,Fintype.card_fin,hr,pow_succ],?_⟩
    intro h he
    apply both _ _ (hl h he)
    obtain ⟨e,he,hh⟩ := he
    unfold small
    rw [pow_one,pow_one,Fintype.card_fin]
    have hb : s.count h ≤ 3*R := few he hh
    omega

theorem repeatPanels (H : ℕ) (ha : (4*R-1)*A < a) (L : ℕ) {M : ℕ} (hm : M ≤ K) :
    Provides ((K+1)*a) H (((4*R)^L)^M) L
      (fun h => ∃ j, 0 < j ∧ j ≤ M ∧ ∃ e < R, h = j*a+A*e) := by
  induction M with
  | zero =>
    exact ⟨Unit,inferInstance,empty _ _,by simp,fun _ ⟨_,hh,hh',_⟩ => by omega⟩
  | succ M ih =>
    obtain ⟨I,hI,r,hr,hl⟩ := ih (by omega)
    obtain ⟨J,hJ,s,hs,ht⟩ := copies H ha hm L
    refine ⟨I × J,inferInstance,r.join s,by rw [Fintype.card_prod,hr,hs,pow_succ],?_⟩
    rintro h ⟨j,hj,hj',he⟩
    rcases Nat.eq_or_lt_of_le hj' with rfl|hw
    · simpa only [zero_add] using both _ _ (trivial r h) (ht h he)
    exact both _ _ (hl _ ⟨j,hj,by omega,he⟩) (trivial s h)

theorem obtain_panel (H : ℕ) (ha : (4*R-1)*A < a) (K L : ℕ) :
    ∃ r : Panel ((K+1)*a) H (Fin (((4*R)^L)^K)), ∀ j, 0 < j → j ≤ K →
      ∀ e < R, r.small (j*a+A*e) L := by
  obtain ⟨I,hI,r,hc,h⟩ := repeatPanels H ha L (le_refl K)
  let l := (Fintype.equivFinOfCardEq hc).symm
  let s : Panel ((K+1)*a) H _ :=
    ⟨r.u ∘ l,r.v ∘ l,r.split.comp l.injective,fun k h1 h2 => (r.late k h1 h2).comp l.injective⟩
  refine ⟨s,?_⟩
  intro j hj hk e he
  have hi (k : ℕ) : s.count k = r.count k := by
    unfold count
    congr 1
    ext y
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩;exact ⟨l i,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨l.symm i,by simp [s,proj]⟩
  unfold small
  rw [hi,Fintype.card_fin,← hc]
  exact h _ ⟨j,hj,hk,e,he,rfl⟩

end Panel

end SignedPairs
