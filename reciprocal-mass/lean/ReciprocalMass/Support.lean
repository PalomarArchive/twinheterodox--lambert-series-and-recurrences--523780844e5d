module

public import ReciprocalMass.Dilation

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical

def Unbounded (A : ℕ → Prop) : Prop := ∀ N : ℕ, ∃ d > N, A d

/-- A positive exponent with nonzero grouped coefficient is a dilate. -/
theorem covers {A : ℕ → Prop} [DecidablePred A] {S : Finset ℕ} {c : ℕ → ℚ}
    {d : ℕ} (hp : ∀ j ∈ S, 0 < j) (hd : 0 < d) (hc : grouped A S c d ≠ 0) :
    ∃ j ∈ S, ∃ m : ℕ, 0 < m ∧ A m ∧ d = j*m := by
  by_contra h
  apply hc
  apply sum_eq_zero
  intro j hj
  apply ite_eq_right
  intro h'
  have he := Nat.mul_div_cancel' h'.1
  have ha := hp j hj
  exact h ⟨j,hj,d/j, Nat.div_pos (Nat.le_of_dvd hd h'.1) ha, h'.2, he.symm⟩

theorem dilated_mass {A B : ℕ → Prop} {S : Finset ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hp : ∀ j ∈ S, 0 < j)
    (hb : ∀ d, 0 < d → B d → ∃ j ∈ S, ∃ m : ℕ, 0 < m ∧ A m ∧ d = j*m) :
    mass B x ≤ (∑ j ∈ S, (1:ℝ) / j) * mass A x := by
  let col (j : ℕ) := (through A x).image (fun m : ℕ => j*m)
  let term (j d : ℕ) : ℝ := if d ∈ col j then 1 / (d:ℝ) else 0
  have hterm (j d) : 0 ≤ term j d := by unfold term; split <;> positivity
  calc
    _ ≤ ∑ d ∈ through B x, ∑ j ∈ S, term j d := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd0,hdx,hdB⟩ := (mem_through hx).mp hd
      obtain ⟨j,hj,m,hm,hmA,rfl⟩ := hb d hd0 hdB
      have hmx : (m:ℝ) ≤ x :=
        (show (m:ℝ) ≤ (↑(j*m):ℝ) by exact_mod_cast Nat.le_mul_of_pos_left m (hp j hj)).trans hdx
      have hmem : j*m ∈ col j := mem_image_of_mem _ ((mem_through hx).mpr ⟨hm,hmx,hmA⟩)
      exact (ite_eq_left hmem : term j (j*m) = _).symm.le.trans
        (single_le_sum (f := fun i => term i (j*m)) (fun i _ => hterm _ _) hj)
    _ = ∑ j ∈ S, ∑ d ∈ through B x, term j d := sum_comm
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun j hj => ?_
      unfold term
      rw [← sum_filter]
      calc
        _ ≤ ∑ d ∈ col j, (1:ℝ)/d := sum_le_sum_of_subset_of_nonneg
          (fun d hd => (mem_filter.mp hd).2) (fun _ _ _ => by positivity)
        _ = _ := by
          unfold col mass
          rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (hp j hj) he),mul_sum]
          exact sum_congr rfl fun m _ => by simp [mul_comm]

def T (x : ℝ) := log (log x)

/-- A zero lower limit. The ratio is eventually nonnegative. -/
def Thin (A : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ x : ℝ in atTop, mass A x * log (T x) / T x < ε

theorem large_T : Tendsto T atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop

def Lower (A : ℕ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop, δ * T x / log (T x) ≤ mass A x

theorem thin_excludes {A B : ℕ → Prop} {D : ℝ} (h : Thin A)
    (hm : ∀ᶠ x : ℝ in atTop, mass B x ≤ D * mass A x) :
    ¬ Lower B := by
  rintro ⟨δ,hd,hl⟩
  have hp : 0 < |D| + 1 := by positivity
  obtain ⟨x,hx,hxm,hxl,hT⟩ :=
    ((h _ (div_pos hd hp)).and_eventually
      (hm.and (hl.and (large_T.eventually (eventually_gt_atTop 1))))).exists
  have hl' := log_pos hT
  have ht := zero_lt_one.trans hT
  have hh := (div_le_iff₀ hl').mp hxl
  have hn : 0 ≤ mass A x := sum_nonneg fun _ _ => by positivity
  have hu := hxm.trans (mul_le_mul_of_nonneg_right
    (show D ≤ |D| + 1 by linarith [le_abs_self D]) hn)
  rw [lt_div_iff₀ hp,div_mul_eq_mul_div,div_lt_iff₀ ht] at hx
  exact (not_le.mpr hx) (by nlinarith only [hh,mul_le_mul_of_nonneg_right hu hl'.le])

/-- The proof of the dilation equivalence from the coefficient theorem. -/
theorem dilation_of_lower {b : ℕ} (hb : 2 ≤ b)
    (main : ∀ a : ℕ → ℤ, Bounded a → Unbounded (support a) →
      (∃ q : ℚ, value b a = q) → Lower (support a))
    (A : ℕ → Prop) [DecidablePred A] (hA : Thin A) (S : Finset ℕ)
    (hp : ∀ j ∈ S, 0 < j) (c : ℕ → ℚ) :
    (∃ q : ℚ, combination b A S c = q) ↔
      ∀ᶠ n : ℕ in atTop, grouped A S c n = 0 := by
  refine ⟨fun h => ?_, finite_group hb hp⟩
  obtain ⟨a,ha,hq,he⟩ := rational_clear hb hp h
  have hm : ∀ᶠ x in atTop, mass (support a) x ≤ (∑ j ∈ S, (1:ℝ) / j) * mass A x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact dilated_mass hx hp fun d hd hs => covers hp hd ((he d).mp hs)
  by_contra hn
  apply thin_excludes hA hm
  apply main a ha _ hq
  intro N
  by_contra! hN
  apply hn
  filter_upwards [eventually_gt_atTop N] with n hn
  exact not_ne_iff.mp (mt (he n).mpr (hN n hn))

end ReciprocalMass
