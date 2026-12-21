module

public import FormPrimes.Power.Board

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

variable {m J j k i l H A D n u v z w e r b L : ℕ} {S P E : Finset ℕ}

def startAt (z v m j e : ℕ) : ℕ := v^e*(z-m+j)-j

theorem primary (z v m : ℕ) : startAt z v m m 0 = z-m := by simp [startAt]

theorem secondary (z v m j r b k : ℕ) :
    startAt z v m j (r*b*k) = offset (z-m) v r b j k := by
  rw [startAt,offset,pow_mul]

theorem locate (hz : m ≤ z) (hv : 0 < v) (j i e : ℕ) :
    ((startAt z v m j e+i:ℕ):ℤ) = location z v m j i e := by
  have h : j ≤ v^e*(z-m+j) := (Nat.le_add_left _ _).trans
    (Nat.le_mul_of_pos_left _ (pow_pos hv _))
  rw [startAt,Nat.cast_add,Nat.cast_sub h,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_sub hz,location]
  ring

theorem agree_row {N : ℕ} (hz : m ≤ z) (hw : m ≤ w) (hv : 0 < v)
    (he : z ≡ w [MOD N]) (j i e : ℕ) :
    startAt z v m j e+i ≡ startAt w v m j e+i [MOD N] := by
  rw [← Int.natCast_modEq_iff,locate hz hv,locate hw hv]
  exact location_mod m j i e he Nat.ModEq.rfl

def legal (m J j k : ℕ) :=
  0 < j ∧ j ≤ J ∧ j ≠ m ∧ 0 < k ∧ k ≤ j

namespace Assignment
variable {R : Assignment m J S}

theorem force (h : R.fits (r*b) z v H) (hs : S ⊆ P)
    (hr : 0 < r) (hb : 2 ≤ b) (hz : m ≤ z) (hv : 0 < v)
    (hj : legal m J j k) (hi : 0 < i) (hi' : i ≤ 4*J) (hne : i ≠ j) :
    Killed P r b i (offset (z-m) v r b j k + i) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hj
  let f := fun l => R.key (j,k,i,l)
  have hm (l) (hl : l ∈ range i) : (j,k,i,l) ∈ board m J :=
    board_mem.mpr ⟨h1,h2,h3,h4,h5,hi,hi',hne,mem_range.mp hl⟩
  refine ⟨(range i).image f,?_,?_,?_⟩
  · intro p hp
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    exact hs (R.member (hm l hl))
  · rw [card_image_iff.mpr _,card_range]
    intro x hx y hy he
    exact congrArg (fun s : Slot => s.2.2.2) (R.inj (hm x hx) (hm y hy) he)
  intro p hp
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
  rw [← secondary]
  exact (h _ (hm l hl)).exact_at (R.prime _ (R.member (hm l hl))) (by positivity)
    (locate hz hv _ _ _)

theorem clear_tail (h : R.fits n z v H) (hz : m ≤ z) (hv : 0 < v)
    (hj : j ≤ J) (hi : 4*J < i) (hi' : i ≤ H) (he : e ≤ n*J) :
    (startAt z v m j e+i).Coprime (grid S n) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨⟨x,k,y,l⟩,hs,rfl⟩ := mem_image.mp (R.onto.symm.subset hp)
  apply (R.prime _ hp).coprime_pow_of_not_dvd
  rw [← Int.natCast_dvd_natCast,locate hz hv]
  have hy : y ≤ 4*J := (board_mem.mp hs).2.2.2.2.2.2.1
  exact (h _ hs).clear j i e hj hi' he (Or.inr (Or.inr (by dsimp;omega)))

theorem clear_first (h : R.fits n z v H) (hm : m ≤ J) (hz : m ≤ z) (hv : 0 < v)
    (hi : i ≤ H) : (z-m+i).Coprime (grid S n) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨⟨x,k,y,l⟩,hs,rfl⟩ := mem_image.mp (R.onto.symm.subset hp)
  apply (R.prime _ hp).coprime_pow_of_not_dvd
  rw [← primary z v m,← Int.natCast_dvd_natCast,locate hz hv]
  exact (h _ hs).clear m i 0 hm hi (Nat.zero_le _) (Or.inr (Or.inl
    (Ne.symm (board_mem.mp hs).2.2.1)))

end Assignment

structure Readable (a : ℕ → ℤ) (b L J m u : ℕ) : Prop where
  size : u+J ≤ L
  approx : close a b (fun i => u+i) J (1/(b:ℝ)^m/2)

structure Ready (a : ℕ → ℤ) (r b L J m z v : ℕ) : Prop where
  big : m ≤ z
  first : Readable a b L J m (z-m)
  other : ∀ j k, legal m J j k → Readable a b L (4*J) j (offset (z-m) v r b j k)

def matchedErrors (E : Finset ℕ) (n J m z w v : ℕ) :=
  ∀ j e i, j ≤ J → e ≤ n*J → 0 < i → i ≤ 4*J →
    (j = m ∧ e = 0 ∧ i ≤ J ∨ ∃ k, legal m J j k ∧ e = n*k) →
    Same E (startAt z v m j e+i) (startAt w v m j e+i)

end PowerClasses
