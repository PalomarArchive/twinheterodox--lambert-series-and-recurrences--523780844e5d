module

public import SignedPairs.Mirror

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

/-- A finite set of integer lines, with no coincidences in the late range. -/
structure Panel (B H : ℕ) (I : Type) where
  u : I → ℕ
  v : I → ℕ
  split : Function.Injective u
  late : ∀ h, B ≤ h → h ≤ H → Function.Injective (fun i => v i + h*u i)

namespace Panel

variable {I J : Type} [Fintype I] [Fintype J] {B H : ℕ}

def proj (r : Panel B H I) (h : ℕ) i := r.v i + h * r.u i

def count (r : Panel B H I) (h : ℕ) := #(univ.image (r.proj h))

def small (r : Panel B H I) (h L : ℕ) := 4^L*r.count h ≤ 3^L*Fintype.card I

theorem size (r : Panel B H I) (h : ℕ) : r.count h ≤ Fintype.card I :=
  card_image_le.trans (le_of_eq card_univ)

theorem inj {X Y : Type} {u : X → ℕ} {v : Y → ℕ} {m : ℕ}
    (pos : 0 < m) (hu : Function.Injective u) (hv : Function.Injective v)
    (cap : ∀ i, u i < m) : Function.Injective (fun z : X × Y => u z.1 + m*v z.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change u i + m*v j = u k + m*v l at h
  have he := congrArg (· % m) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (cap _)] at he
  obtain rfl := hu he
  exact Prod.ext rfl (hv (Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel h)))

variable (r : Panel B H I) (s : Panel B H J)

def radix := 1 + univ.sup (fun i => r.u i + r.proj H i)

theorem big (i : I) : r.u i + r.proj H i < r.radix :=
  (le_sup (f:=fun i => r.u i + r.proj H i) (mem_univ i)).trans_lt (by unfold radix;omega)

def join : Panel B H (I × J) where
  u z := r.u z.1 + r.radix*s.u z.2
  v z := r.v z.1 + r.radix*s.v z.2
  split := inj (by unfold radix;omega) r.split s.split (fun i => by have := r.big i;omega)
  late := by
    intro h hl ht
    convert inj (m:=r.radix) (by unfold radix;omega) (r.late h hl ht) (s.late h hl ht) ?_ using 1
    · funext z
      ring
    intro i
    have := r.big i
    unfold proj at this
    have := Nat.mul_le_mul_right (r.u i) ht
    omega

theorem count_join (h : ℕ) : (r.join s).count h ≤ r.count h * s.count h := by
  let t := (univ.image (r.proj h)) ×ˢ (univ.image (s.proj h))
  have hs : univ.image ((r.join s).proj h) ⊆ t.image (fun z => z.1 + r.radix*z.2) := by
    intro x hx
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨(r.proj h i,s.proj h j),mem_product.mpr
      ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩,?_⟩
    simp only [proj,join];ring
  exact (card_le_card hs).trans (card_image_le.trans (le_of_eq (card_product _ _)))

theorem both {h x y : ℕ} (p : r.small h x) (q : s.small h y) :
    (r.join s).small h (x+y) := by
  unfold small at *
  rw [pow_add,pow_add,Fintype.card_prod]
  apply (Nat.mul_le_mul_left _ (r.count_join s h)).trans
  rw [mul_mul_mul_comm, mul_mul_mul_comm (3^x)]
  exact Nat.mul_le_mul p q

theorem trivial (h : ℕ) : r.small h 0 := by simpa [small] using r.size h

end Panel

end SignedPairs
