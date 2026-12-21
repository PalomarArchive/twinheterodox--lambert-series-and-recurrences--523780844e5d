module

public import RareRepeats.Blocks

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
variable {s : Finset ℕ} {N r K H a z : ℕ} {e : Bool} {α : ℝ}

theorem telescoping (K : ℕ) (hr : 2 ≤ r) :
    K/r^2 + K/r ≤ K/(r-1) := by
  have hp : 0 < r := by omega
  have h1 := Nat.div_mul_le_self K (r^2)
  have h2 := Nat.div_mul_le_self K r
  have h3 := Nat.mul_le_mul_right (r-1) h2
  have h4 := Nat.mul_le_mul_left (K/r^2*r) (Nat.sub_le r 1)
  have h5 : K*(r-1)+K = K*r := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ r by omega)]
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  apply le_of_mul_le_mul_right _ hp
  linarith only [h1,h3,h4,h5]

theorem sum_bound (K : ℕ) (ha : 2 ≤ a) (hz : a ≤ z) :
    (∑ r ∈ Ico a z, 20*(K/r^2+1)) + 20*(K/(z-1)) ≤ 20*(K/(a-1) + z) := by
  induction z,hz using Nat.le_induction with
  | base => simp
  | succ z hz ih =>
    rw [sum_Ico_succ_top hz,Nat.add_sub_cancel]
    have := telescoping K (ha.trans hz)
    omega

theorem stages (ha : 2 ≤ a) (hz : a ≤ z) (hn : 0 < N)
    (hs : Dim H) (hw : ∀ r ∈ Ico a (z+1), District H r N)
    (sp : Spaced N K s)
    (h : ∀ i ∈ s, ∃ m, 2^a*N < m ∧ m ≤ 2^z*N ∧ ∃ f, Failed N i m e α f) :
    s.card ≤ 20*(K/(a-1) + (z+1)) := by
  have h1 (i) (hi : i ∈ s) : ∃ r ∈ Ico a (z+1), Chunk N r e α i := by
    obtain ⟨m,ml,mu,f,hf⟩ := h i hi
    have h2 := (Nat.le_div_iff_mul_le hn).mpr ml.le
    have h3 : m/N ≠ 0 := by
      have : 0 < 2^a := by positivity
      omega
    have h4 : m/N < 2^(z+1) := by
      rw [Nat.div_lt_iff_lt_mul hn,pow_succ,mul_right_comm]
      have : 0 < 2^z*N := by positivity
      omega
    exact ⟨Nat.log 2 (m/N),mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) h2,
      Nat.log_lt_of_lt_pow h3 h4⟩,m,(Nat.le_div_iff_mul_le hn).mp (Nat.pow_log_le_self 2 h3),
      (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_pow_succ_log_self (by decide) _),f,hf⟩
  apply (cover_count (p:=fun r => Chunk N r e α) (b:=fun r => 20*(K/r^2+1)) h1
    (fun r hr => (hw r hr).chunk hs (sp.mono (filter_subset _ _))
      (fun _ h' => (mem_filter.mp h').2))).trans
  exact (Nat.le_add_right ..).trans (sum_bound K ha (Nat.le_succ_of_le hz))

end Trial
end RareRepeats
