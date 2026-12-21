module

public import FormPrimes.Power.Rigidity

@[expose] public section
noncomputable section
namespace PowerClasses
open Filter Finset
open scoped Classical

def Classes (A : ℕ → Bool) (r : ℕ) : Prop :=
  (∃ n : ℕ, 0 < n ∧ A n = true) ∧
  ∀ k n : ℕ, 0 < k → 0 < n → A (k^r*n) = A n

def Series (b : ℕ) (a : ℕ → ℤ) (y : ℝ) : Prop :=
  Bounded a ∧ HasSum (fun n : ℕ => (a n:ℝ)/((b:ℝ)^n-1)) y

def digit (A : ℕ → Bool) (n : ℕ) : ℤ :=
  if n ≠ 0 ∧ A n then 1 else 0

variable {b r : ℕ} {a g : ℕ → ℤ} {y z : ℝ} {A : ℕ → Bool}

theorem Series.val (h : Series b a y) : value b a = y := h.2.tsum_eq

theorem Series.rat (h : Series b a y) (hr : ∃ q : ℚ, y = q) : RationalValue b a :=
  by unfold RationalValue;rw [h.val];exact hr

theorem Series.scale (h : Series b a y) (c : ℤ) :
    Series b (fun n => c*a n) ((c:ℝ)*y) := by
  obtain ⟨M,hM⟩ := h.1
  refine ⟨⟨c.natAbs*M,fun n => ?_⟩,?_⟩
  · rw [Nat.cast_mul,Int.natCast_natAbs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hM n) (abs_nonneg _)
  simpa only [Int.cast_mul,mul_div_assoc] using h.2.mul_left (c:ℝ)

theorem Series.add (h : Series b a y) (h' : Series b g z) :
    Series b (fun n => a n + g n) (y+z) := by
  obtain ⟨M,hM⟩ := h.1
  obtain ⟨N,hN⟩ := h'.1
  refine ⟨⟨M+N,fun n => ?_⟩,?_⟩
  · rw [Nat.cast_add]; exact (abs_add_le ..).trans (add_le_add (hM n) (hN n))
  simpa only [Int.cast_add,add_div] using h.2.add h'.2

theorem Series.sum {ι : Type} {s : Finset ι} {f : ι → ℕ → ℤ} {v : ι → ℝ}
    (h : ∀ i ∈ s, Series b (f i) (v i)) :
    Series b (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp [Series,Bounded]
  | @insert i s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem digitSeries (hb : 2 ≤ b) (A : ℕ → Bool) :
    Series b (digit A) (L b A) := by
  have h : ∀ n, |digit A n| ≤ (↑(1:ℕ):ℤ) := by intro n;unfold digit;split <;> simp
  refine ⟨⟨1,h⟩,?_⟩
  have h' : (fun n : ℕ => (digit A n:ℝ)/((b:ℝ)^n-1)) =
      (fun n : ℕ => if A n then 1/((b:ℝ)^n-1) else 0) := by
    ext n
    by_cases hn : n = 0 <;> cases hA : A n <;> simp [digit,hn,hA]
  unfold L
  rw [← h']
  exact (expansion hb h).1.hasSum

theorem Stable.sum {ι : Type} {s : Finset ι} {f : ι → ℕ → ℤ}
    (h : ∀ i ∈ s, Stable (f i) r) :
    Stable (fun n => ∑ i ∈ s, f i n) r := by
  filter_upwards [(eventually_all_finset s).mpr h] with p hp
  exact fun hpr n hn => sum_congr rfl fun i hi => hp i hi hpr n hn

theorem stable_digit (hA : Classes A r) : Stable (digit A) r := by
  exact Eventually.of_forall fun p hp n hn => by
    have := hp.pos
    simp [digit,hA.2 p n hp.pos hn,hn.ne',this.ne']

theorem sparse_sum {ι : Type} {s : Finset ι} {f g : ι → ℕ → ℤ}
    (h : ∀ i ∈ s, Sparse fun n => f i n ≠ g i n) :
    Sparse (fun n => ∑ i ∈ s, f i n ≠ ∑ i ∈ s, g i n) := by
  refine (Sparse.union (T:=fun i n => f i n ≠ g i n) h).sub ?_
  exact fun n _ he => by
    by_contra! hh
    exact he (sum_congr rfl hh)

end PowerClasses
