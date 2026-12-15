module
public import MersenneShifts.Endpoint
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {x : ℝ} {A u v : Word} {L J t s i k M C W : ℕ}

theorem Trial.split (h : Trial x A u i t L) (hi : J ≤ i) (hJ : 2*J > i+2) :
    mass u J L = (∑ d ∈ Icc J L, (selection u d:ℝ) * ordinary d) + correction i := by
  have hiL := h.later.le.trans h.endAt
  rw [add_comm _ (correction i),← sub_eq_iff_eq_add,mass,← sum_sub_distrib,sum_eq_single_of_mem i (mem_Icc.mpr ⟨hi,hiL⟩)]
  · norm_num [selection,h.switch,unitDigit,correction]
  · intro d hd hne
    rcases h.single hJ (mem_Icc.mp hd).1 hne with hd'|hd' <;>
      simp [selection,hd',unitDigit,value,ordinary]

theorem early (h : Trial x A u i t L) (h' : Trial x A v k s L)
    (hM : Enough L C M) (hj : 12 ≤ J) (hm : 10*M ≤ J) (hc : 2 ≤ C) (hl : 2*J ≤ L)
    (hi : J ≤ i) (hk : i < k)
    (ht : 5*t ≤ 8*J) (hs : 5*s ≤ 8*J) : False := by
  have hit := h.later
  have hks := h'.later
  let b := max t s + 1
  have hb : b+M < 2*J := by unfold b; omega
  have htb : t < b := by unfold b; omega
  have hsb : s < b := by unfold b; omega
  have hgap : ∀ d, J < d → d ≤ b → selection u d = selection v d := by
    apply gap_selection le_rfl (by omega : b+M ≤ L) (by omega : J < b)
    · intro m _ hm d hd hdiv hlt
      have := double_le hdiv hlt
      have := (mem_Icc.mp hd).1
      omega
    · rw [selection,selection,h.done _ htb,h'.done _ hsb]
    · have := Nat.mul_le_mul_right J hc
      exact h.bound h' hM (by omega) hi (by omega) (by omega) (by omega) (by omega)
  have he : ∀ d ∈ Icc J L, selection u d = selection v d := by
    intro d hd
    by_cases he : d = i
    · subst d; norm_num [selection,h.switch,h'.keep _ hk,h.old.selected,unitDigit]
    by_cases hd' : d < i
    · rw [selection,selection,h.keep _ hd',h'.keep _ (hd'.trans hk)]
    by_cases hb' : d ≤ b
    · exact hgap d (by omega) hb'
    rw [selection,selection,h.done _ (by omega),h'.done _ (by omega)]
  have he' := mass_eq (hi.trans (hit.le.trans h.endAt)) (u:=u) (v:=v)
    (fun d hd => (h.keep _ (by omega)).trans (h'.keep _ (by omega)).symm)
  rw [h.split hi (by omega),h'.split (hi.trans hk.le) (by omega),
    sum_congr rfl (g:=fun d => (selection v d:ℝ)*ordinary d) (fun d hd => by rw [he d hd])] at he'
  have h1 := (delta_short (show 12 ≤ i by omega)).1
  have h2 := (delta_short (show 12 ≤ k by omega)).2.1
  have h3 : z k^2 ≤ z (i+1)^2 := pow_le_pow_left₀ (zp _).le (za hk) _
  rw [zs] at h3
  have h4 := za (show 2*i ≤ 2*t by omega)
  rw [show z (2*i) = z i^2 by unfold z; rw [mul_comm,pow_mul]] at h4
  linarith [h.upper,h'.lower,sq_nonneg (z i)]

/-- A later eligible index in a short interval pays for the earlier switch. -/
theorem affordable (hk : Eligible x A k)
    (hg : 12 ≤ i) (hik : i < k) (hk' : k+2 ≤ 2*i) : correction i < x-totalAt A i := by
  have hh : totalAt A i ≤ totalAt A (k-1) := by
    refine sum_le_sum_of_subset_of_nonneg (range_mono (show i+1 ≤ k-1+1 by omega)) ?_
    intro d hd _
    rcases hk.valid d (by have := mem_range.mp hd; omega) with h|⟨_,h⟩
    · simp [value,h]
    unfold value
    split
    · exact le_rfl
    · exact (one_div_pos.mpr (sub_pos.mpr h)).le
  have ht := hk.fits.1
  rw [show totalAt A k = totalAt A (k-1) + ordinary k by
    have he := step_total A (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k),hk.selected] at he
    simpa [value,ordinary] using he] at ht
  have hz := za hk'
  rw [show z (2*i) = z i^2 by unfold z; rw [mul_comm,pow_mul],zs,zs] at hz
  linarith [(delta_short hg).2.1,(ord_bounds (show 1 ≤ k by omega)).1,sq_nonneg (z k),zp k]

end MersenneShifts.Stages.Binary
