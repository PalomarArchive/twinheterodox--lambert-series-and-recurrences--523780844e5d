module

public import ReciprocalMass.Integer

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical Topology

variable {a : ℕ → ℤ}

/-- The two prescribed lists agree around their central entry, and the
later arguments have a uniform exponential bound independent of the record. -/
structure Matched (r : Record a) (m J : ℕ) (d e : ℕ → ℕ) : Prop where
  first : d m = r.t
  second : e m = r.t / r.p
  agree : ∀ j, 0 < j → j ≤ J → j ≠ m → 3*j < 3*m + r.P → d j = e j
  size : ∀ j, 0 < j → j ≤ J → 3*m + r.P ≤ 3*j →
    (d j:ℝ) ≤ exp (60*↑(j-m)) ∧ (e j:ℝ) ≤ exp (60*↑(j-m))

theorem separate {b : ℕ} (hb : 2 ≤ b) (ha : Bounded a) (hu : Unbounded (support a)) :
    ∃ (m : ℕ) (r : Record a) (ε : ℝ), 0 < m ∧ 6*m < r.P ∧ 0 < ε ∧
      ∀ J, m ≤ J → ∀ d e : ℕ → ℕ, Matched r m J d e →
      close a b d J ε → close a b e J ε → False := by
  obtain ⟨C,hC⟩ := ha
  let m := C+1
  have hm : 0 < m := by omega
  have hmc : C < b^m := (show C < m by omega).trans
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb m))
  let ε := (1 / (b:ℝ)^m) / 3
  have hep : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,hg⟩ := geometric_digit (m := m) hC hb
  obtain ⟨L,hL⟩ := finite_geometric (show 0 < 2*K by positivity) hep
  obtain ⟨r,hr⟩ := records hu (6*m + 3*L) (by omega)
  refine ⟨m,r,ε,hm,by omega,hep,fun J hJ d e h hd he => ?_⟩
  obtain ⟨k,hk⟩ := hd
  obtain ⟨l,hl⟩ := he
  let A := (a r.t:ℝ) / (b:ℝ)^m
  let g (i : ℕ) := readDigit a b d i - readDigit a b e i - if i = m-1 then A else 0
  have hsmall : |∑ i ∈ range J, g i| < ε := by
    apply hL J m
    intro i hi
    by_cases h₀ : i = m-1
    · left
      unfold g readDigit A
      rw [ite_eq_left h₀,show i+1 = m by omega,h.first,h.second,← sub_div,
        ← Int.cast_sub,r.center,sub_self]
    unfold g
    rw [ite_eq_right h₀,sub_zero]
    by_cases ht : 3*(i+1) < 3*m+r.P
    · left
      rw [readDigit,readDigit,h.agree _ (by omega) (by omega) (by omega) ht,sub_self]
    right
    have hsz := h.size (i+1) (by omega) hi (le_of_not_gt ht)
    refine ⟨by omega,(abs_sub _ _).trans ?_⟩
    have h₁ := hg _ _ hsz.1
    have h₂ := hg _ _ hsz.2
    rw [show m + (i+1-m) = i+1 by omega] at h₁ h₂
    unfold readDigit
    linarith
  have hh : |preview a b d J - preview a b e J - A| < ε := by
    simpa only [g, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr
      (show m-1 < J by omega)),preview] using hsmall
  have key : 3*ε ≤ |((k-l:ℤ):ℝ) - A| := by
    unfold ε A
    rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact central_gap r.nz (hC _) hmc _
  rw [Int.cast_sub] at key
  rw [abs_lt] at hk hl hh
  rcases le_abs.mp key with h | h <;> linarith

end ReciprocalMass
