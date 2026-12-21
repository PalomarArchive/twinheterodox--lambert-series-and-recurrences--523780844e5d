module

public import FormPrimes.Power.Stamp

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Lines
open scoped Classical

abbrev Slot := ℕ × ℕ × ℕ × ℕ

def board (m J : ℕ) : Finset Slot :=
  (Icc 1 J ×ˢ Icc 1 J ×ˢ Icc 1 (4*J) ×ˢ range (4*J)).filter
    fun s => s.1 ≠ m ∧ s.2.1 ≤ s.1 ∧ s.2.2.1 ≠ s.1 ∧ s.2.2.2 < s.2.2.1

theorem board_bound (m J : ℕ) : (board m J).card ≤ 16*J^4 := by
  refine (card_filter_le ..).trans ?_
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range]
  exact le_of_eq (by ring)

variable {m J j k i l H A D n u v z : ℕ} {S P : Finset ℕ}

theorem board_mem : (j,k,i,l) ∈ board m J ↔
    1 ≤ j ∧ j ≤ J ∧ j ≠ m ∧ 1 ≤ k ∧ k ≤ j ∧ 1 ≤ i ∧ i ≤ 4*J ∧ i ≠ j ∧ l < i := by
  simp only [board,mem_filter,mem_product,mem_Icc,mem_range]
  omega

def grid (S : Finset ℕ) (n : ℕ) := ∏ p ∈ S, p^n

structure Assignment (m J : ℕ) (S : Finset ℕ) where
  key : Slot → ℕ
  inj : Set.InjOn key ↑(board m J)
  onto : (board m J).image key = S
  prime : ∀ p ∈ S, Nat.Prime p

theorem assign (hs : S.card = (board m J).card) (hp : ∀ p ∈ S, Nat.Prime p) :
    Nonempty (Assignment m J S) := by
  let f := equivOfCardEq hs.symm
  let g (s : Slot) := if h : s ∈ board m J then (f ⟨s,h⟩).val else 0
  have hg (s : Slot) (h : s ∈ board m J) : g s = (f ⟨s,h⟩).val := by simp [g,h]
  refine ⟨⟨g,?_,?_,hp⟩⟩
  · intro a ha b hb he
    rw [hg _ ha,hg _ hb] at he
    exact congrArg Subtype.val (f.injective (Subtype.ext he))
  ext p
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    rw [hg _ hs]
    exact (f ⟨s,hs⟩).property
  intro h
  let s := f.symm ⟨p,h⟩
  exact mem_image.mpr ⟨s.val,s.property,(hg _ s.property).trans
    (congrArg Subtype.val (f.apply_symm_apply ⟨p,h⟩))⟩

namespace Assignment

variable (R : Assignment m J S)

theorem member {s : Slot} (h : s ∈ board m J) : R.key s ∈ S :=
  R.onto.subset (mem_image_of_mem R.key h)

theorem combine (hn : 0 < n) (f : Slot → ℕ)
    (hf : ∀ s ∈ board m J, ¬R.key s ∣ f s) :
    ∃ x : ℕ, x.Coprime (grid S n) ∧
      ∀ s ∈ board m J, x ≡ f s [MOD (R.key s)^n] := by
  have hp := fun s h => R.prime (R.key s) (R.member h)
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset f (fun s => (R.key s)^n) (board m J)
    (fun s h => pow_ne_zero _ (hp s h).ne_zero)
    (fun s hs t ht hne => Nat.coprime_pow_primes _ _ (hp s hs) (hp t ht)
      (fun he => hne (R.inj hs ht he)))
  refine ⟨x,Nat.coprime_prod_right_iff.mpr ?_,hx⟩
  intro p h
  rw [← R.onto] at h
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  exact (hp s hs).coprime_pow_of_not_dvd
    (fun hd => hf s hs (((hx s hs).dvd_iff (dvd_pow_self _ hn.ne')).mp hd))

def fits (n z v H : ℕ) :=
  ∀ s ∈ board m J, Stamp (R.key s) n z v m s.1 s.2.2.1 (n*s.2.1) J H (n*J)

theorem move (h : R.fits n z v H) (hn : 0 < n) {w y : ℕ}
    (hz : z ≡ w [MOD grid S n]) (hv : v ≡ y [MOD grid S n]) : R.fits n w y H := by
  intro s hs
  have hd := dvd_prod_of_mem (fun p => p^n) (R.member hs)
  exact (h s hs).move hn (hz.of_dvd hd) (hv.of_dvd hd)

theorem prescribe (hn : 2 ≤ n) (hd : 0 < D) (hm : m ≤ J) (hH : 4*J ≤ H)
    (hp : ∀ p ∈ S, ¬p ∣ A ∧ D < p ∧ H < p ∧ expense D J (n*J) H < p) :
    ∃ u v : ℕ, u.Coprime (grid S n) ∧ v.Coprime (grid S n) ∧ R.fits n (A*u^D) v H := by
  have aux (s : Slot) (hs : s ∈ board m J) :
      ∃ x y : ℕ, ¬R.key s ∣ x ∧ ¬R.key s ∣ y ∧
        Stamp (R.key s) n (A*x^D) y m s.1 s.2.2.1 (n*s.2.1) J H (n*J) := by
    obtain ⟨j,k,i,l⟩ := s
    obtain ⟨ha,hD,h1,h2⟩ := hp _ (R.member hs)
    obtain ⟨_,hj,hej,hk,hk',_,hi,hei,_⟩ := board_mem.mp hs
    exact stamp_exists (R.prime _ (R.member hs)) ha hd hD (by omega) h1 hj hm
      (hi.trans hH) hei hej (Nat.mul_pos (by omega) hk) (Nat.mul_le_mul_left _
        (hk'.trans hj)) h2 hn
  choose! f g hf hg hs using aux
  obtain ⟨x,hx,hx'⟩ := R.combine (by omega : 0 < n) f hf
  obtain ⟨y,hy,hy'⟩ := R.combine (by omega : 0 < n) g hg
  exact ⟨x,y,hx,hy,fun s h => (hs s h).move (by omega)
    (((hx' s h).symm.pow _).mul_left A) (hy' s h).symm⟩

end Assignment
end PowerClasses
