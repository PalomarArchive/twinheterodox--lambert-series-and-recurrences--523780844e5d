module

public import FormPrimes.Repeat

@[expose] public section
noncomputable section
namespace FormPrimes
open Filter Finset PowerClasses
open scoped Classical

variable {ι : Type} {s : Finset ι} {j : ι → ℕ} {b : ℕ}
  {A B : ι → ℕ → Bool} {a g : ℕ → ℤ} {y : ℝ}

def combination (b : ℕ) (s : Finset ι) (j : ι → ℕ) (c : ι → ℚ) (A : ι → ℕ → Bool) : ℝ :=
  ∑ i ∈ s, (c i:ℝ) * L ((b:ℝ)^j i) (A i)

def weight (s : Finset ι) (j : ι → ℕ) (c : ι → ℚ) (A : ι → ℕ → Bool) (n : ℕ) : ℚ :=
  ∑ i ∈ s, if j i ∣ n ∧ A i (n / j i) then c i else 0

def grouped (s : Finset ι) (j : ι → ℕ) (d : ι → ℤ) (A : ι → ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ s, d i * dil (j i) (digit (A i)) n

def RatVal (y : ℝ) := ∃ q : ℚ, y = q

theorem clear (s : Finset ι) (c : ι → ℚ) :
    ∃ (D : ℕ) (d : ι → ℤ), 0 < D ∧ ∀ i ∈ s, (d i:ℚ) = D*c i := by
  let D := ∏ i ∈ s, (c i).den
  refine ⟨D,fun i => (D / (c i).den : ℕ) * (c i).num,prod_pos (fun i _ => (c i).den_pos),?_⟩
  intro i hi
  have hd : (c i).den ∣ D := dvd_prod_of_mem (fun i => (c i).den) hi
  rw [Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num,mul_comm (c i),← mul_assoc,
    ← Nat.cast_mul,Nat.div_mul_cancel hd]

variable {D : ℕ} {c : ι → ℚ} {d : ι → ℤ}

theorem grouped_eq (hj : ∀ i ∈ s, 0 < j i) (hd : ∀ i ∈ s, (d i:ℚ) = D*c i)
    (A : ι → ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    (grouped s j d A n:ℚ) = D * weight s j c A n := by
  unfold grouped weight
  rw [Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases h : j i ∣ n
  · have hq := Nat.div_pos (Nat.le_of_dvd hn h) (hj i hi)
    cases ha : A i (n / j i) <;> simp [dil,h,digit,hq.ne',ha,hd i hi]
  simp [dil,h]

theorem grouped_series (hb : 2 ≤ b) (hj : ∀ i ∈ s, 0 < j i)
    (hd : ∀ i ∈ s, (d i:ℚ) = D*c i) (A : ι → ℕ → Bool) :
    Series b (grouped s j d A) (D * combination b s j c A) := by
  have he : (D:ℝ) * combination b s j c A =
      ∑ i ∈ s, (d i:ℝ) * plus b (A i) (j i) := by
    unfold combination
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have h : (d i:ℝ) = (D:ℝ) * c i := by exact_mod_cast hd i hi
    rw [h,mul_assoc]; rfl
  rw [he]
  exact Series.sum (s:=s) (f:=fun i n => d i * dil (j i) (digit (A i)) n)
    (v:=fun i => (d i:ℝ)*plus b (A i) (j i))
    (fun i hi => (plusSeries hb (A i) (hj i hi)).scale (d i))

theorem grouped_sparse (he : ∀ i ∈ s, Sparse fun n => B i n ≠ A i n) (j : ι → ℕ) (d : ι → ℤ) :
    Sparse (fun n => grouped s j d B n ≠ grouped s j d A n) := by
  apply sparse_sum (f:=fun i n => d i * dil (j i) (digit (B i)) n)
    (g:=fun i n => d i * dil (j i) (digit (A i)) n)
  intro i hi
  apply ((he i hi).dilate (j i)).sub
  intro n _ h
  by_cases hd : j i ∣ n
  · refine ⟨hd,fun he' => h ?_⟩
    simp only [dil,digit,he']
  exact (h (by simp [dil,hd])).elim

theorem scaled_rat (hD : 0 < D) : RatVal ((D:ℝ) * y) ↔ RatVal y := by
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q/D,?_⟩
    rw [Rat.cast_div,Rat.cast_natCast,← hq,mul_div_cancel_left₀ _ (by positivity)]
  rintro ⟨q,rfl⟩
  exact ⟨D*q,by simp⟩

theorem support_rat (hs : Series b a y) (h : ∀ᶠ n in atTop, a n = 0) : RatVal y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨∑ n ∈ range N, (a n:ℚ) / ((b:ℚ)^n-1),?_⟩
  rw [← hs.2.tsum_eq,tsum_eq_sum (s:=range N) (fun n hn => ?_)]
  · simp
  simp [hN n (le_of_not_gt (mt mem_range.mpr hn))]

end FormPrimes
