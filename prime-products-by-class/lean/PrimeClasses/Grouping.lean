module

public import PrimeClasses.Residues
public import PrimeClasses.Independence

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
variable {D : ℕ} [NeZero D]

def residueSum (b : ℕ) (k : ℕ × (ZMod D)ˣ) : ℝ :=
  ∑' m : ℕ, if congruent k m then 1/((b:ℝ)^m-1) else 0

theorem grouped (b : ℕ) (hb : 2 ≤ b) (k : ℕ × (ZMod D)ˣ) :
    residueSum b k = ∑ j ∈ group k, products (classes D) b j := by
  let f := fun j m => if layer (classes D) j m then 1/((b:ℝ)^m-1) else 0
  have hs (j) (_ : j ∈ group k) : Summable (f j) := (convergence (classes_disjoint D) b j hb).1
  apply Eq.trans _ (Summable.tsum_finsetSum hs)
  refine tsum_congr fun m => ?_
  by_cases h : congruent k m
  · obtain ⟨j,hj,hl⟩ := (congruent_iff k m).mp h
    rw [sum_eq_single_of_mem j hj,ite_eq_left h]
    · exact (ite_eq_left hl).symm
    intro l _ hn
    exact ite_eq_right fun hl' => hn (hl'.2.2.symm.trans hl.2.2)
  rw [ite_eq_right h]
  exact (sum_eq_zero (fun j hj => ite_eq_right fun hl => h ((congruent_iff k m).mpr ⟨j,hj,hl⟩))).symm

theorem residue_independent (D : ℕ) [NeZero D] (b : ℕ) (I : Finset (ℕ × (ZMod D)ˣ))
    (q : (ℕ × (ZMod D)ˣ) → ℚ) (r : ℚ) (hb : 2 ≤ b) (hk : ∀ k ∈ I, 0 < k.1)
    (h : (r:ℝ) + ∑ k ∈ I, (q k:ℝ)*residueSum b k = 0) :
    r = 0 ∧ ∀ k ∈ I, q k = 0 := by
  have hd : (I : Set (ℕ × (ZMod D)ˣ)).PairwiseDisjoint group := by
    intro k _ l _ hn
    exact disjoint_left.mpr fun j hj hj' => hn (((group_iff _ _).mp hj).symm.trans ((group_iff _ _).mp hj'))
  let J := I.biUnion group
  have hn : ∀ j ∈ J, j ≠ 0 := by
    intro j hj he
    obtain ⟨k,hm,hk'⟩ := mem_biUnion.mp hj
    have hp := hk k hm
    rw [← (group_iff _ _).mp hk',he] at hp
    simp [label,deg] at hp
  have he : (r:ℝ) + ∑ j ∈ J, (q (label j):ℝ)*products (classes D) b j = 0 := by
    rw [show J = I.biUnion group from rfl,sum_biUnion hd]
    refine Eq.trans (congrArg ((r:ℝ) + ·) ?_) h
    apply sum_congr rfl
    intro k _
    rw [grouped b hb,mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [(group_iff _ _).mp hj]
  obtain ⟨hr,hq⟩ := independent (classes_disjoint D) (classes_prime D) (classes_infinite D)
    b J (fun j => q (label j)) r hb hn he
  refine ⟨hr,?_⟩
  intro k hm
  obtain ⟨j,hj⟩ := group_nonempty k (hk k hm)
  have hz := hq j (mem_biUnion.mpr ⟨k,hm,hj⟩)
  rwa [(group_iff _ _).mp hj] at hz

theorem mixed : Irrational (residueSum 2 (2,(-1 : (ZMod 4)ˣ))) := by
  rintro ⟨r,hr⟩
  let k : ℕ × (ZMod 4)ˣ := (2,-1)
  have h : ((-r:ℚ):ℝ) + ∑ t ∈ ({k} : Finset _), ((1:ℚ):ℝ)*residueSum 2 t = 0 := by
    simp [k,hr]
  have hv := (residue_independent 4 2 {k} (fun _ => 1) (-r) (by decide) (by simp [k]) h).2
  exact one_ne_zero (hv k (mem_singleton_self _))

end PrimeClasses
