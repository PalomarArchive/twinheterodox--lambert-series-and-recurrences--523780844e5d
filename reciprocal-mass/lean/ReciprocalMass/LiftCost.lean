module

public import ReciprocalMass.LiftGood

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical Topology

theorem split_replace {p d u h : ℕ} (hp : p.Prime) (hd : 0 < d) (hu : 0 < u)
    (hh : 0 < h) (hv : h ∣ replace p d u) : h/part p h ∣ d ∧ part p h ∣ u := by
  have hv' := (Nat.factorization_le_iff_dvd hh.ne' (replace_pos p u hd).ne').mpr hv
  constructor
  · apply (Nat.factorization_le_iff_dvd (Nat.div_pos (part_le hh) (part_pos ..)).ne' hd.ne').mp
    intro q
    rw [part,Nat.factorization_ordCompl]
    by_cases he : q = p
    · subst q; simp
    have hvq := hv' q
    rw [factor_replace hp hd,ite_eq_right he] at hvq
    simpa [he] using hvq
  · apply (hp.pow_dvd_iff_le_factorization hu.ne').mpr
    have hvp := hv' p
    rwa [factor_replace hp hd,ite_eq_left rfl] at hvp

def charge (d : ℕ → ℕ) (J h : ℕ) : ℝ :=
  h * ∑ j ∈ Icc 1 J, mark (h ∣ d j)

theorem charge_nn (d : ℕ → ℕ) (J h : ℕ) : 0 ≤ charge d J h :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => mark_nn _)

namespace Record
variable {a : ℕ → ℤ} (r : Record a) {m h J N : ℕ}

theorem first_count (hm : 6*m < r.P) (hh : 0 < h) (J : ℕ) :
    charge (r.first m) J h ≤ ((r.t+J:ℕ):ℝ) := by
  apply divisible_count hh
  · exact fun j hj => ⟨r.first_pos hm _,Nat.add_le_add (Nat.sub_le ..) (mem_Icc.mp hj).2⟩
  · exact fun _ _ _ _ e => Nat.add_left_cancel e

theorem lift_count (hm : 6*m < r.P) (hh : 0 < h) (hJ : J ≤ N) {j : ℕ} (hj : j ≤ J) :
    h * (∑ i ∈ range N, mark (h ∣ r.lift i-m+j)) ≤ ((r.P+1:ℕ):ℝ)*N := by
  rw [← Nat.cast_mul]
  apply divisible_count hh
  · intro i hi
    have hu := r.large_lift hm i
    have hv := r.lift_bound (mem_range.mp hi)
    rw [Nat.succ_mul]
    omega
  intro i _ k _ he
  have hu := r.large_lift hm i
  have hv := r.large_lift hm k
  apply r.lift_inj
  change r.lift i-m+j = r.lift k-m+j at he
  omega

theorem second_count (hm : 6*m < r.P) (hh : 0 < h) (hJ : J ≤ N) :
    ∑ i ∈ range N, charge (r.second m i) J h ≤
      ((r.P+1:ℕ):ℝ)*N*↑(r.t+J:ℕ) := by
  let w := part r.p h
  let v := h / w
  have hw : 0 < w := part_pos ..
  have hv : 0 < v := Nat.div_pos (part_le hh) hw
  have he : (h:ℝ) = (v:ℝ)*w := by exact_mod_cast (Nat.div_mul_cancel (part_dvd r.p h)).symm
  unfold charge
  rw [← mul_sum,sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (r.first_count hm hv J) (by positivity))
  unfold charge
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hu (i) := r.large_lift hm i
  have hs (i) := split_replace r.prime (r.first_pos hm j)
    (show 0 < r.lift i-m+j by have := hu i; omega) hh
  by_cases hd : v ∣ r.first m j
  · rw [mark_yes hd, mul_one,he,mul_assoc,mul_comm _ (v:ℝ)]
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (r.lift_count hm hw hJ (mem_Icc.mp hj).2)) (by positivity)
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mark_le fun h => (hs i h).2)
      (by positivity)
  have hz (i) : mark (h ∣ r.second m i j) = 0 := mark_no fun h => hd (hs i h).1
  rw [mark_no hd,mul_zero,mul_zero,sum_eq_zero (fun i _ => hz i),mul_zero]


def total (d : ℕ → ℕ) (J W : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ e ∈ S, charge d J (e.gcd W) / (e:ℝ)

theorem total_nn (d : ℕ → ℕ) (J W : ℕ) (S : Finset ℕ) : 0 ≤ total d J W S :=
  sum_nonneg fun _ _ => div_nonneg (charge_nn ..) (by positivity)

theorem total_first (hm : 6*m < r.P) {W : ℕ} (hW : 0 < W) (S : Finset ℕ) (J : ℕ) :
    total (r.first m) J W S ≤ (↑(r.t+J:ℕ):ℝ) * ∑ e ∈ S, (1:ℝ) / e := by
  rw [total,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (r.first_count hm (Nat.gcd_pos_of_pos_right _ hW) _)
    (by positivity)

theorem total_second (hm : 6*m < r.P) {W : ℕ} (hW : 0 < W) (S : Finset ℕ) (hJ : J ≤ N) :
    ∑ i ∈ range N, total (r.second m i) J W S ≤
      (↑(r.P+1:ℕ):ℝ)*N*↑(r.t+J:ℕ) * ∑ e ∈ S, (1:ℝ) / e := by
  unfold total
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_div,← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (r.second_count hm (Nat.gcd_pos_of_pos_right _ hW) hJ)
    (by positivity)

def rate : ℝ := 4 * (r.P+1:ℝ) * (r.t+1:ℝ)

theorem rate_pos : 0 < r.rate := by unfold rate; positivity

theorem good_cost (hm : 6*m < r.P) {W H : ℕ} (hW : 0 < W) (S : Finset ℕ)
    (hJ : 0 < J) (hH : J ≤ H) {R : ℝ} (hR : 0 < R) (hs : ∑ e ∈ S, (1:ℝ)/e ≤ R) :
    ∃ i, r.Good i H ∧ total (r.first m) J W S ≤ r.rate*J*R ∧
      total (r.second m i) J W S ≤ r.rate*J*R := by
  let E := (r.P+1:ℝ)*(r.t+J:ℝ)*R
  have he : 0 < E := by unfold E; positivity
  have hb : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have h0 : (r.t:ℝ) + J ≤ (r.t+1:ℝ) * J := by nlinarith [Nat.cast_nonneg (α:=ℝ) r.t]
  have h2 : 2*E ≤ r.rate*J*R := by
    unfold rate E
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h0 (show 0 ≤ (r.P:ℝ)+1 by positivity)) hR.le
    linarith only [h₁,he]
  obtain ⟨i,_,hg,hi⟩ := r.choose_good (J := H) le_rfl (hJ.trans_le hH)
    (fun i => total_nn (r.second m i) J W S) he (by
      refine (r.total_second hm hW S hH).trans ?_
      push_cast
      unfold E
      refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
      ring)
  refine ⟨i,hg,(r.total_first hm hW S J).trans (le_trans ?_ h2),hi.trans h2⟩
  push_cast
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  have he' : (r.t+J:ℝ)*R ≤ E := by
    unfold E
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by simp)
  linarith

end Record
end ReciprocalMass
