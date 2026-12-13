module

public import PrimePairs.Record

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {R : ℕ}

def pack (R : ℕ) (v : ι → ℕ) :=
  Nat.ofDigits R (List.ofFn (v ∘ (Fintype.equivFin ι).symm))

theorem pack_lt (hR : 1 < R) (v : ι → ℕ) (h : ∀ i, v i < R) :
    pack R v < R ^ Fintype.card ι := by
  have hl : ∀ a ∈ List.ofFn (v ∘ (Fintype.equivFin ι).symm), a < R := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    apply h
  simpa only [List.length_ofFn,pack] using Nat.ofDigits_lt_base_pow_length hR hl

theorem unpack (hR : 1 < R) (v w : ι → ℕ) (hv : ∀ i, v i < R) (hw : ∀ i, w i < R)
    (he : pack R v = pack R w) : v = w := by
  have bound (u : ι → ℕ) (hu : ∀ i, u i < R) :
      ∀ a ∈ List.ofFn (u ∘ (Fintype.equivFin ι).symm), a < R := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    apply hu
  have h := List.ofFn_injective (Nat.ofDigits_inj_of_len_eq hR
    (by simp only [List.length_ofFn]) (bound v hv) (bound w hw) he)
  exact (Fintype.equivFin ι).symm.surjective.injective_comp_right h

theorem pack_linear (R k : ℕ) (v w : ι → ℕ) :
    pack R (fun i => k * v i + w i) = k * pack R v + pack R w := by
  have aux (n : ℕ) (u z : Fin n → ℕ) :
      Nat.ofDigits R (List.ofFn fun i => k * u i + z i) =
        k * Nat.ofDigits R (List.ofFn u) + Nat.ofDigits R (List.ofFn z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.ofFn_succ,Nat.ofDigits_cons]
      rw [ih (fun i => u i.succ) (fun i => z i.succ)]
      ring
  exact aux _ (v ∘ (Fintype.equivFin ι).symm) (w ∘ (Fintype.equivFin ι).symm)

abbrev Pos (K J : ℕ) := Fin K × Fin J
abbrev Rows (K J : ℕ) (Z : Type) := Pos K J → Z

variable {Z : Type} {K J : ℕ}

def code (R : ℕ) (u : ℕ → Z → ℕ) (x : Rows K J Z) :=
  pack R (fun i => u (i.1.val+1) (x i))

theorem code_inj (hR : 1 < R) {f : ℕ → Z → ℕ}
    (hf : ∀ k < K, ∀ z, f (k+1) z < R) (hi : ∀ k < K, Function.Injective (f (k+1))) :
    Function.Injective (code (K:=K) (J:=J) R f) := by
  intro x y h
  have he := unpack hR (fun i : Pos K J => f (i.1.val+1) (x i)) (fun i => f (i.1.val+1) (y i)) (fun i => hf i.1.val i.1.isLt (x i))
    (fun i => hf i.1.val i.1.isLt (y i)) h
  exact funext fun i => hi _ i.1.isLt (congrFun he i)

theorem code_lt (hR : 1 < R) {f : ℕ → Z → ℕ}
    (hf : ∀ k < K, ∀ z, f (k+1) z < R) (x : Rows K J Z) :
    code R f x < R ^ (K*J) := by
  simpa only [code,Fintype.card_prod,Fintype.card_fin] using
    pack_lt hR (fun i : Pos K J => f (i.1.val+1) (x i)) (fun i => hf _ i.1.isLt _)

theorem combine (R h : ℕ) (u v : ℕ → Z → ℕ) (x : Rows K J Z) :
    h * code R u x + code R v x = code R (fun t z => h*u t z + v t z) x :=
  (pack_linear R h (fun i : Pos K J => u (i.1.val+1) (x i))
    (fun i => v (i.1.val+1) (x i))).symm

/-- Losing a quarter of the possible digits for one depth at each of J
places compresses the entire image by a factor of at most (3/4)^J. -/
theorem compress [Fintype Z] (R : ℕ) (f : ℕ → Z → ℕ) (k : Fin K)
    (h : 4*(univ.image (f (k.val+1))).card ≤ 3*Fintype.card Z) :
    4^J*(univ.image (code (K:=K) (J:=J) R f)).card ≤ 3^J*Fintype.card (Rows K J Z) := by
  let s := fun i : Pos K J => univ.image (f (i.1.val+1))
  have hsub : univ.image (code (K:=K) (J:=J) R f) ⊆ (Fintype.piFinset s).image (pack R) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨fun i => f (i.1.val+1) (x i),
      Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem _ (mem_univ _)),rfl⟩
  have hw (n : ℕ) : (∏ i : Pos K J, if k = i.1 then n else 1) = n^J := by
    rw [Fintype.prod_prod_type]
    change (∏ t : Fin K, ∏ _ : Fin J, if k = t then n else 1) = _
    simp only [prod_const,card_univ,Fintype.card_fin,ite_pow,one_pow]
    exact Fintype.prod_ite_eq k (fun _ => n^J)
  have hc := (card_le_card hsub).trans card_image_le
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [Fintype.card_piFinset,Fintype.card_pi,← hw 4,← hw 3,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod
  intro i _
  by_cases e : k = i.1
  · subst k
    simpa only [s,ite_true] using h
  · simp only [ite_eq_right e,one_mul]
    exact card_image_le.trans_eq (card_univ)

end PrimePairs
