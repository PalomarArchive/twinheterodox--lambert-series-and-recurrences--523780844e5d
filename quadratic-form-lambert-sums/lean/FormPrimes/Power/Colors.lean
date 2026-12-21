module

public import FormPrimes.Power.Sums

@[expose] public section
noncomputable section
namespace PowerClasses
open Filter Finset
open scoped Classical

def Colors (b r : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (A B : ℕ → ℕ → Bool),
    (∀ i ∈ s, Classes (A i) r) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n, 0 < n → A i n = true → A j n = false) →
    (∀ i ∈ s, Sparse fun n => B i n ≠ A i n) →
    ∀ c : ℕ → ℤ, (∃ q : ℚ, (∑ i ∈ s, (c i:ℝ)*L b (B i)) = q) →
      ∀ i ∈ s, c i = 0

theorem colored {b r : ℕ} (hb : 2 ≤ b) (hr : 0 < r) (hq : searchFor b r) :
    Colors b r := by
  intro s A B ha hd hs c hv
  let f (a : ℕ → ℕ → Bool) (i n : ℕ) := c i * digit (a i) n
  have he : Series b (fun n => ∑ i ∈ s, f B i n) (∑ i ∈ s, (c i:ℝ)*L b (B i)) :=
    Series.sum (f:=f B) (v:=fun i => (c i:ℝ)*L b (B i))
      (fun i _ => (digitSeries hb (B i)).scale _)
  have hg : Stable (fun n => ∑ i ∈ s, f A i n) r := by
    apply Stable.sum (f:=f A)
    intro i hi
    filter_upwards [stable_digit (ha i hi)] with p hp
    intro h n hn
    unfold f
    rw [hp h n hn]
  have hh : Sparse fun n => ∑ i ∈ s, f B i n ≠ ∑ i ∈ s, f A i n := by
    apply sparse_sum (f:=f B) (g:=f A)
    intro i hi
    exact (hs i hi).sub fun n _ h e => h (by simp [f,digit,e])
  have hz := (rigidity hr hg hh hq he.1 (he.rat hv)).2
  intro i hi
  obtain ⟨n,hn,ha'⟩ := (ha i hi).1
  have h' := hz n hn
  rw [sum_eq_single_of_mem i hi fun j hj hji => by
    simp [f,digit,hd i hi j hj hji.symm n hn ha']] at h'
  simpa [f,digit,hn.ne',ha'] using h'

end PowerClasses
