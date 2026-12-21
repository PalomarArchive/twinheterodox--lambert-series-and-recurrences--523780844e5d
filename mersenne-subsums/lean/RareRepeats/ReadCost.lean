module

public import RareRepeats.Separate

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh Filter Topology
variable {f : ℕ → ℕ} {N k m H Y V J : ℕ} {e : Bool} {α : ℝ} {P : Finset ℕ}

def light (j : ℕ) := q j * (2 * Mesh.bound j)

def Dim (H : ℕ) := 4 ≤ H ∧ ∀ J, cost light H J ≤ 1/1000

theorem dim_exists : ∃ H, Dim H := by
  have hs : Summable light := by
    have hh := (summable_nat_add_iff 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one 161 (r:=(1/2:ℝ)) (by norm_num))
    apply (hh.mul_right (384 * Real.exp 2000)).congr
    intro j
    simp only [Nat.cast_add,Nat.cast_one,pow_succ (1/2:ℝ) j,light,q,Mesh.bound]
    generalize ((j:ℝ)+1)^161 = x
    ring
  have ht := (hs.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (show (∑' j, light j) - 1/1000 < ∑' j, light j by linarith)))
  obtain ⟨H,hH⟩ := eventually_atTop.1 ht
  refine ⟨H+4,⟨by omega,?_⟩⟩
  intro J
  have hh := hH (H+4+1) (by omega)
  have hl (j) : 0 ≤ light j := by unfold light q Mesh.bound; positivity
  have hd : Disjoint (range (H+4+1)) (Ioc (H+4) J) := by
    simp only [disjoint_left,mem_range,mem_Ioc]
    omega
  have hx := hs.sum_le_tsum (range (H+4+1) ∪ Ioc (H+4) J) (fun j _ => hl j)
  rw [sum_union hd] at hx
  unfold cost
  linarith

def bright (f : ℕ → ℕ) (m Y j : ℕ) := q j * (column f 1 m (Y+j):ℝ)

theorem Setup.read_cost (u : Setup N H Y V P) (s : Pick H P Y V J)
    (h : Failed N k m e α f) (hm : m < Y) (hs : Dim H) (hj : H ≤ J) :
    signal P Y f / 16 ≤ cost (bright f m Y) 0 J ∧
    cost (bright f m Y) 0 J ≤ signal P Y f / 16 + 609/1000 := by
  have hh := hs.1
  let mark := fun j => q j * (if j = 4 then signal P Y f else 0)
  have he : cost mark 0 H = signal P Y f / 16 := by
    simp only [cost,mark,mul_ite,mul_zero,sum_ite_eq',mem_Ioc,hh,and_true]
    norm_num [q]
    ring
  have hc (j) (hj : j ∈ Ioc 0 H) :
      mark j ≤ bright f m Y j ∧ bright f m Y j ≤ mark j + q j * plain H j := by
    have hl := u.separate s h hm (mem_Icc.mpr (mem_Ioc.mp hj) : j ∈ Icc 1 H)
    unfold bright mark
    rw [←mul_add]
    exact ⟨mul_le_mul_of_nonneg_left hl.1 (qp j).le,mul_le_mul_of_nonneg_left hl.2 (qp j).le⟩
  have h1 : cost mark 0 H ≤ cost (bright f m Y) 0 H := sum_le_sum fun j h' => (hc j h').1
  have h2 : cost (bright f m Y) 0 H ≤ cost mark 0 H + cost (fun j => q j * plain H j) 0 H := by
    unfold cost
    rw [← sum_add_distrib]
    exact sum_le_sum fun j h' => (hc j h').2
  have h3 : 0 ≤ cost (bright f m Y) H J := by
    apply sum_nonneg
    intro j hj'
    have := mem_Ioc.mp hj'
    exact mul_nonneg (qp j).le (h.col_cap (by omega)).1
  have h4 : cost (bright f m Y) H J ≤ cost light H J := by
    apply sum_le_sum
    intro j hj'
    have := mem_Ioc.mp hj'
    exact mul_le_mul_of_nonneg_left ((h.col_cap (by omega)).2.trans
      (mul_le_mul_of_nonneg_left (s.few j hj') (by norm_num))) (qp j).le
  rw [cost_join _ (Nat.zero_le H) hj]
  constructor <;> linarith [hs.2 J,plain_bound H (by omega)]

end Trial
end RareRepeats
