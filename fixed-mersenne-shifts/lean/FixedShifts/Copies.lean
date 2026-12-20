module
public import FixedShifts.Failure

@[expose] public section
noncomputable section
namespace FixedShifts
open Finset
open scoped Classical

theorem unit_mul (i j : ℕ) : unitAt (i+j) = unitAt i * unitAt j := by
  simp [unitAt,pow_add,mul_comm]

theorem unit_lt {i : ℕ} (hi : 0 < i) : unitAt i < 1 :=
  lt_of_le_of_lt (unit_anti (show 1 ≤ i from hi)) (by norm_num [unitAt])

def shift (E : ℕ → Bool) (d : ℕ) : ℕ := if E (d-1) then 1 else 0
def hit (E : ℕ → Bool) (d l : ℕ) : Prop :=
  shift E d < l ∧ d-shift E d ∣ l-shift E d

def hits (E : ℕ → Bool) (A : Finset ℕ) (l : ℕ) : Finset ℕ := A.filter fun d => hit E d l

theorem mem_hits {E : ℕ → Bool} {A : Finset ℕ} {d l : ℕ} :
    d ∈ hits E A l ↔ d ∈ A ∧ hit E d l := mem_filter

theorem shift_le (E : ℕ → Bool) (d : ℕ) : shift E d ≤ 1 := by unfold shift; split <;> omega

theorem hit_iff {E : ℕ → Bool} {d l : ℕ} (hd : 3 ≤ d) :
    hit E d l ↔ ∃ j : ℕ, d+j*(d-shift E d) = l := by
  have := shift_le E d
  have h : 0 < d - shift E d := by omega
  constructor
  · rintro ⟨hl,j,hj⟩
    cases j with
    | zero => simp at hj; omega
    | succ j =>
      rw [mul_comm,add_mul,one_mul] at hj
      exact ⟨j,by omega⟩
  · rintro ⟨j,rfl⟩
    refine ⟨by omega,j+1,?_⟩
    rw [mul_comm,mul_add,mul_one]
    omega

theorem weight_expansion (E : ℕ → Bool) {d : ℕ} (hd : 3 ≤ d) :
    HasSum (fun l : ℕ => if hit E d (l+1) then unitAt (l+1) else 0)
      (weight E (d-1)) := by
  let p := d - shift E d
  have hp : 0 < p := by unfold p; have := shift_le E d; omega
  let g := fun j : ℕ => d-1 + j*p
  have inj : Function.Injective g := fun _ _ h => Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h)
  apply (inj.hasSum_iff ?_).mp
  · have hs : unitAt d * (1 - unitAt p)⁻¹ = weight E (d-1) := by
      have hh : (2:ℝ)^d = 2^p * 2^(shift E d) := by
        rw [← pow_add,show p + shift E d = d by unfold p; have := shift_le E d; omega]
      have ht : (1:ℝ) < 2^p := one_lt_pow₀ (by norm_num) hp.ne'
      unfold unitAt weight
      rw [Nat.sub_add_cancel (show 1 ≤ d by omega),hh,
        show (if 2 ≤ d-1 ∧ E (d-1) then (2:ℝ) else 1) = 2^(shift E d) by
          simp [shift, show 2 ≤ d-1 by omega]]
      field_simp
    rw [← hs]
    apply HasSum.congr_fun ((hasSum_geometric_of_lt_one (unit_pos p).le (unit_lt hp)).mul_left (unitAt d))
    intro j
    have hg : g j+1 = d+j*p := by unfold g; omega
    have ok : hit E d (g j+1) := (hit_iff hd).mpr ⟨j,hg.symm⟩
    rw [Function.comp_apply,ite_eq_left ok,hg,unit_mul d,mul_comm j]
    simp only [unitAt,pow_mul,div_pow,one_pow]
  · intro l hl
    apply ite_eq_right
    rw [hit_iff hd]
    rintro ⟨j,hj⟩
    exact hl ⟨j,show d-1 + j*(d-shift E d) = l by omega⟩

theorem expansion (E : ℕ → Bool) {A : Finset ℕ} (ha : ∀ d ∈ A, 3 ≤ d) :
    HasSum (fun l : ℕ => (#(hits E A (l+1)):ℝ) * unitAt (l+1)) (amount E A) := by
  refine (hasSum_sum (s:=A) (f:=fun d l => if hit E d (l+1) then unitAt (l+1) else 0)
    (a:=fun d => weight E (d-1)) (fun d hd => weight_expansion E (ha d hd))).congr_fun ?_
  intro l
  simp [hits,← sum_filter]

def reading (E : ℕ → Bool) (A : Finset ℕ) (y : ℕ) :=
  ∑' j, (#(hits E A (y+(j+1))):ℝ) * unitAt (j+1)

theorem read_sum (E : ℕ → Bool) {A : Finset ℕ} (ha : ∀ d ∈ A, 3 ≤ d) (y : ℕ) :
    ∃ r : ℕ, HasSum (fun j => (#(hits E A (y+(j+1))):ℝ) * unitAt (j+1))
      (2^y * amount E A - r) := by
  have h := ((hasSum_nat_add_iff' y).mpr (expansion E ha)).mul_left (2^y)
  refine ⟨∑ i ∈ range y, #(hits E A (i+1)) * 2^(y-(i+1)),?_⟩
  rw [mul_sub] at h
  have he : (2:ℝ)^y * (∑ i ∈ range y, (#(hits E A (i+1)):ℝ) * unitAt (i+1)) =
      ↑(∑ i ∈ range y, #(hits E A (i+1)) * 2^(y-(i+1))) := by
    rw [mul_sum,Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    push_cast
    have ht : (2:ℝ)^y = 2^(y-(i+1))*2^(i+1) := by
      rw [← pow_add,Nat.sub_add_cancel (mem_range.mp hi)]
    rw [ht,unitAt]
    field_simp
  rw [he] at h
  refine h.congr_fun fun j => ?_
  rw [show j+y+1=y+(j+1) by omega,unit_mul y,show unitAt y = 1/2^y from rfl]
  field_simp

end FixedShifts
