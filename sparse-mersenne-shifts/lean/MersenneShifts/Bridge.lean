module
public import MersenneShifts.Edges
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {j L M C T n l q r y : ℕ} {x : ℝ} {u v : Word} {S : Finset ℕ}

theorem load_trunc (u : Word) (hy : y ≤ n) : load (trunc u n) j L y = load u j L y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    have he : column (trunc u n) j L (y+1) = column u j L (y+1) := by
      apply sum_congr rfl
      intro d _
      by_cases hd : d ∣ y+1
      · rw [trunc,ite_eq_left ((Nat.le_of_dvd (by omega : 0 < y+1) hd).trans hy)]
      simp [bits,hd]
    rw [load,load,ih (by omega),he]

theorem two_carry (h : Scale j L C M) (hu : Ready x u n) (hv : Ready x v l)
    (he : ∀ d < j, u d = v d) (hn : n ≤ L) (hl : l ≤ L)
    (hy : j ≤ y) (hy1 : y ≤ n) (hy2 : y ≤ l) :
    |carry u v j L y| ≤ 2^M := by
  obtain ⟨hc,hm,hj,hp⟩ := h.basic
  have := (Nat.pow_le_pow_right hp (by decide : 1 ≤ 10)).trans hj
  rw [pow_one] at this
  have ok {a : Word} {t : ℕ} (hr : Ready x a t) (i : ℕ) (_ : i ≤ L) : valid (trunc a t i) := by
    unfold trunc
    split
    · exact hr.alphabet _ ‹_›
    · exact .inl rfl
  have agree : ∀ d < j, trunc u n d = trunc v l d := by
    intro d hd
    simp [trunc,show d ≤ n by omega,show d ≤ l by omega,he d hd]
  have ht : |totalAt (trunc u n) L - totalAt (trunc v l) L| ≤ 4*z y := by
    rw [padded _ hn,padded _ hl,abs_le]
    constructor <;> linarith [hu.positive,hv.positive,hu.room,hv.room,
      (tail_bounds n).2,(tail_bounds l).2,za hy1,za hy2,zp y]
  have h1 := close_carry h.bound (by omega : 3 ≤ j) (by omega) (ok hu) (ok hv) agree
    ((hy1.trans hn).trans h.size.le) ht
  rwa [carry,load_trunc _ hy1,load_trunc _ hy2] at h1

def around (E : Finset ℕ) := E ∪ E.image (fun i => i-1)

theorem outside {E : Finset ℕ} (h : y ∉ around E) : y ∉ E ∧ y+1 ∉ E := by
  refine ⟨fun h1 => h (mem_union.mpr (.inl h1)),fun h1 => h (mem_union.mpr (.inr ?_))⟩
  exact mem_image.mpr ⟨y+1,h1,by simp⟩

theorem bridge (h : Scale j L C M) (h1 : Side x u S j q n) (h2 : Side x v S j r l)
    (he : ∀ d < j, u d = v d) (hn : 5*T ≤ n) (hl : 5*T ≤ l)
    (hn' : n ≤ L) (hl' : l ≤ L) (hj : j ≤ T) (ht : 10*T ≤ L)
    (hu : (choices x u j n).card ≤ M) (hv : (choices x v j l).card ≤ M)
    (hs : S.card ≤ 550) (hS : ∀ i ∈ S, j ≤ i) :
    ∃ V, Frame u v S V j L C M T := by
  let E := S ∪ choices x u j n ∪ choices x v j l
  let F := (S ×ˢ range (C+1)).image (fun p => p.2*p.1)
  obtain ⟨hc,hm,hj',hp⟩ := h.basic
  have hjp := lt_of_lt_of_le (by positivity : 0 < M^10) hj'
  refine ⟨F ∪ around E,h,hj,ht,fun y hy hy' => two_carry h h1.chain.ready h2.chain.ready he hn' hl'
    hy (by omega) (by omega),hS,fun i hi hi' he => ⟨h1.plain hi (by omega) he,
    h2.plain hi (by omega) he⟩,?_,?_,?_⟩
  · intro i hi k _ hk
    have hk' := Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left k (hS i hi)).trans (hk.trans h.size.le)) hjp
    exact mem_union.mpr (.inl (mem_image.mpr ⟨(i,k),mem_product.mpr
      ⟨hi,mem_range.mpr (by omega)⟩,rfl⟩))
  · intro i hi hi' hiV
    obtain ⟨ha,hb⟩ := outside (show i ∉ around E from fun h => hiV (mem_union.mpr (.inr h)))
    simp only [E,mem_union,not_or] at ha hb
    rw [diff,diff,selection,selection,selection,selection,
      h1.edge hi (by omega) ha.1.1 hb.1.1 ha.1.2 hb.1.2,h2.edge hi (by omega) ha.1.1 hb.1.1 ha.2 hb.2]
  · have hE : E.card ≤ 550+M+M :=
      (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hs hu)) hv)
    have ha : (around E).card ≤ E.card+E.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have hf : F.card ≤ 550*(C+1) := by
      apply card_image_le.trans
      rw [card_product,card_range]
      exact Nat.mul_le_mul_right _ hs
    apply (card_union_le _ _).trans
    have hpow := Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)
    nlinarith

end MersenneShifts.Stages.Binary
