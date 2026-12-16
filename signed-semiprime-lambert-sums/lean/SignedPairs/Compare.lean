module

public import SignedPairs.Residues
public import PrimeWords.Lower

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset


open PrimeWords.Example Filter Topology
open scoped Classical

def signs (m : ℕ) := bit (qr false true) m - bit (qr false false) m

theorem sign_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hh : 2 < p) (hlt : p < q) :
    signs (p*q) = if IsSquare (p : ZMod q) then 1 else -1 := by
  have h (s) : p*q ∈ qr false s ↔ (IsSquare (p : ZMod q) ↔ s = true) := by
    constructor
    · rintro ⟨r,t,hr,ht,_,hrt,e,_,hs⟩
      obtain ⟨rfl,rfl⟩ := ordered_unique hp hq hr ht hlt hrt e
      exact hs
    exact fun he => ⟨p,q,hp,hq,hh,hlt,rfl,by simp,he⟩
  by_cases he : IsSquare (p : ZMod q) <;> simp [signs,bit,h,he]

theorem block_sign {i m : ℕ} (hi : 0 < i) (hm : m ∈ products i) :
    |signs m| = 1 := by
  obtain ⟨p,hp,q,hq,rfl⟩ := product_iff.mp hm
  have hh := index_lt hp
  rw [sign_pair (member hp).2.2 (member hq).2.2 (by omega)
    (earlier (by omega : 2*i < 2*i+1) p hp q hq)]
  split <;> simp

theorem divergent_signs : ¬Summable (fun m => (|signs m|:ℝ)/m) := by
  intro hs
  obtain ⟨S,hS⟩ := summable_iff_vanishing.mp hs
    (Set.Iio 1) (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  let i := S.sup id + 1
  have dj : Disjoint (products i) S := disjoint_left.mpr fun m hm he =>
    (later hm).not_ge ((le_sup (f:=id) he).trans (Nat.le_succ _))
  have he : (∑ m ∈ products i, (|signs m|:ℝ)/m) < 1 := hS _ dj
  have eq (m) (hm : m ∈ products i) : (|signs m|:ℝ)/m = 1/(m:ℝ) := by
    rw [← Int.cast_abs,block_sign (Nat.succ_pos _) hm]
    simp
  rw [sum_congr rfl eq] at he
  exact (family_mass i).not_gt he

def divisorLoad (T n : ℕ) : ℝ :=
  ∑ m ∈ n.divisors.filter (fun d => T < d), (|signs m|:ℝ)

/-- Even the fractional moments are uniformly bounded away from zero in the limit. -/
theorem large_moments (T : ℕ) {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x < (1-Real.exp (-1))^2) :
    ∀ᶠ X : ℕ in atTop, x < (∑ n ∈ Icc 1 X, (divisorLoad T n)^a)/(X:ℝ) := by
  let D := T + (products 0).sup id
  filter_upwards [fractional D ha hx] with X hX
  apply hX.trans_le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro n _
  refine Real.rpow_le_rpow (by positivity) ?_ ha.le
  let S := n.divisors.filter (fun m => D < m ∧ m ∈ E)
  change (#S:ℝ) ≤ _
  have hs : S ⊆ n.divisors.filter (fun m => T < m) := by
    intro m hm
    obtain ⟨hn,hl,_⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hn,(Nat.le_add_right _ _).trans_lt hl⟩
  calc
    _ = ∑ _m ∈ S, (1:ℝ) := by simp
    _ = ∑ m ∈ S, (|signs m|:ℝ) := by
      apply sum_congr rfl
      intro m hm
      obtain ⟨_,hD,i,hi⟩ := mem_filter.mp hm
      have hip : 0 < i := by
        by_contra! hn
        have he : i = 0 := by omega
        subst i
        exact hD.not_ge ((le_sup (f:=id) hi).trans (Nat.le_add_left ..))
      rw [← Int.cast_abs,block_sign hip hi]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

end SignedPairs
