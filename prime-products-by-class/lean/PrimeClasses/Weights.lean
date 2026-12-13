module

public import PrimeClasses.Reduction
public import PrimeProducts.Obstruction

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def wt (w j : ι → ℕ) := ∑ i, w i * j i

theorem weights (I : Finset (ι → ℕ)) (U : Finset ι) :
    ∃ w : ι → ℕ, (∀ i, 0 < w i ↔ i ∈ U) ∧
      ∀ j ∈ I, ∀ k ∈ I, wt w j = wt w k → ∀ i ∈ U, j i = k i := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert a U _ ih =>
    obtain ⟨w,hw,hsep⟩ := ih
    let B := I.sup (wt w) + 1
    let v := fun i => w i + if i=a then B else 0
    have hv (j) : wt v j = wt w j + B*j a := by
      simp [wt,v,add_mul,sum_add_distrib,ite_mul]
    refine ⟨v,?_,?_⟩
    · intro i
      by_cases h : i=a
      · simp [v,h,B]
      simp [v,h,hw]
    intro j hj k hk he i hi
    rw [hv,hv] at he
    have hj' : wt w j < B := Nat.lt_succ_of_le (le_sup hj)
    have hk' : wt w k < B := Nat.lt_succ_of_le (le_sup hk)
    have ha : j a = k a := by
      rcases lt_trichotomy (j a) (k a) with h|h|h
      · have := Nat.mul_le_mul_left B (show j a + 1 ≤ k a from h)
        rw [Nat.mul_add,Nat.mul_one] at this
        omega
      · exact h
      have := Nat.mul_le_mul_left B (show k a + 1 ≤ j a from h)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
    rw [ha] at he
    rcases mem_insert.mp hi with rfl|hi'
    · exact ha
    exact hsep j hj k hk (Nat.add_right_cancel he) i hi'

def active (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (i : ι) :=
  ∃ j ∈ I, z j ≠ 0 ∧ 0 < j i

structure Lead (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (w a : ι → ℕ) : Prop where
  mem : a ∈ I
  nz : z a ≠ 0
  pos : 0 < wt w a
  top : ∀ j ∈ I, z j ≠ 0 → wt w j ≤ wt w a
  unique : ∀ j ∈ I, z j ≠ 0 → wt w j = wt w a → (∀ i, w i = 0 → j i ≤ a i) → j = a

theorem leading (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ)
    (U : Finset ι) (hu : ∃ i ∈ U, active I z i) :
    ∃ w a : ι → ℕ, (∀ i, 0 < w i ↔ i ∈ U) ∧ Lead I z w a := by
  obtain ⟨w,hw,hs⟩ := weights I U
  obtain ⟨i,hi,j,hj,hz,hp⟩ := hu
  let F := I.filter (fun k => z k ≠ 0)
  have hj' : j ∈ F := mem_filter.mpr ⟨hj,hz⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image F (wt w) ⟨j,hj'⟩
  let G := F.filter (fun k => wt w k = wt w u)
  obtain ⟨a,ha,hl⟩ := exists_min_image G deg ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨hf,he⟩ := mem_filter.mp ha
  obtain ⟨ha',hza⟩ := mem_filter.mp hf
  refine ⟨w,a,hw,ha',hza,?_,?_,?_⟩
  · rw [he]
    exact lt_of_lt_of_le (Nat.mul_pos ((hw i).mpr hi) hp)
      ((single_le_sum (f:=fun l => w l * j l) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hm j hj'))
  · exact fun k hk hn => he.symm ▸ hm k (mem_filter.mpr ⟨hk,hn⟩)
  intro k hk hn heq hle
  have hka : ∀ l, k l ≤ a l := by
    intro l
    by_cases h : w l = 0
    · exact hle l h
    exact (hs k hk a ha' heq l ((hw l).mp (Nat.pos_of_ne_zero h))).le
  have hdeg := hl k (mem_filter.mpr ⟨mem_filter.mpr ⟨hk,hn⟩,heq.trans he⟩)
  funext l
  by_contra hne
  exact (not_lt_of_ge hdeg) (sum_lt_sum (fun i _ => hka i)
    ⟨l,mem_univ l,lt_of_le_of_ne (hka l) hne⟩)

end PrimeClasses
