module

public import PowerClasses.Signed

@[expose] public section
noncomputable section
namespace PowerClasses
open Filter Finset
open scoped Classical

def mix (s : Finset ℕ) (c a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ s, c i * dil i a n

def dot (s : Finset ℕ) (c : ℕ → ℤ) (v : ℕ → ℝ) := ∑ i ∈ s, (c i : ℝ)*v i

def group (s t : Finset ℕ) (c d : ℕ → ℤ) (A : ℕ → Bool) (n : ℕ) : ℤ :=
  mix s c (digit A) n + mix t d (reflect A) n

def Relates (b : ℕ) (A : ℕ → Bool) (s t : Finset ℕ) (c d : ℕ → ℤ) :=
  ∃ q : ℚ, dot s c (plus b A) + dot t d (minus b A) = q

def Positive (b : ℕ) (A : ℕ → Bool) :=
  ∀ (s : Finset ℕ) (c : ℕ → ℤ), (∀ i ∈ s, 0 < i) →
    (∃ q : ℚ, dot s c (plus b A) = q) → ∀ i ∈ s, c i = 0

def Joint (b : ℕ) (A : ℕ → Bool) :=
  ∀ (s t : Finset ℕ) (c d : ℕ → ℤ), (∀ i ∈ s, 0 < i) → (∀ i ∈ t, Odd i) →
    Relates b A s t c d → (∀ i ∈ s, c i = 0) ∧ ∀ i ∈ t, d i = 0

variable {b r j : ℕ} {a g c d : ℕ → ℤ} {A B : ℕ → Bool} {s t : Finset ℕ}

theorem group_series (hb : 2 ≤ b) (hs : ∀ i ∈ s, 0 < i) (ht : ∀ i ∈ t, Odd i)
    (c d : ℕ → ℤ) (A : ℕ → Bool) :
    Series b (group s t c d A) (dot s c (plus b A) + dot t d (minus b A)) :=
  (Series.sum (s:=s) (f:=fun i n => c i * dil i (digit A) n) (v:=fun i => (c i:ℝ)*plus b A i)
    (fun i hi => (plusSeries hb A (hs i hi)).scale (c i))).add
  (Series.sum (s:=t) (f:=fun i n => d i * dil i (reflect A) n) (v:=fun i => (d i:ℝ)*minus b A i)
    (fun i hi => (minusSeries hb A (ht i hi)).scale (d i)))

theorem Stable.dilate (h : Stable a r) (hj : 0 < j) : Stable (dil j a) r := by
  filter_upwards [h,eventually_gt_atTop j] with p hp hp'
  intro hpr n hn
  have hco : j.Coprime (p^r) :=
    (hpr.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr hp') (Nat.le_of_dvd hj hd))).symm.pow_right _
  unfold dil
  simp only [hco.dvd_mul_left]
  split
  next h =>
    rw [Nat.mul_div_assoc _ h,hp hpr _ (Nat.div_pos (Nat.le_of_dvd hn h) hj)]
  rfl

theorem stable_reflect (ha : Classes A r) : Stable (reflect A) r := by
  have ho : Stable (odds A) r := by
    filter_upwards [stable_digit ha,eventually_gt_atTop 2] with p hp hp'
    intro h n hn
    simp [odds,hp h n hn,Nat.odd_mul,(h.odd_of_ne_two hp'.ne').pow]
  filter_upwards [stable_digit ha,ho,ho.dilate (j:=2) (by decide)] with p hp he hf
  exact fun h n hn => by unfold reflect;rw [hp h n hn,he h n hn,hf h n hn]

theorem Stable.mix (h : Stable a r) (hs : ∀ i ∈ s, 0 < i) (c : ℕ → ℤ) :
    Stable (mix s c a) r := by
  apply Stable.sum (f:=fun i n => c i * dil i a n)
  intro i hi
  filter_upwards [h.dilate (hs i hi)] with p hp
  exact fun hpr n hn => by rw [hp hpr n hn]

theorem sparse_mix (h : Sparse (fun n => a n ≠ g n)) (s : Finset ℕ) (c : ℕ → ℤ) :
    Sparse (fun n => mix s c a n ≠ mix s c g n) := by
  apply sparse_sum (f:=fun i n => c i * dil i a n) (g:=fun i n => c i * dil i g n)
  intro i _
  exact (h.dilate i).sub fun n _ h' => by
    unfold dil at h'
    split at h'
    next hd => exact ⟨hd,fun e => h' (by rw [e])⟩
    exact (h' rfl).elim

theorem group_rigid (hb : 2 ≤ b) (hr : 0 < r) (hq : searchFor b r)
    (ha : Classes A r) (he : Sparse fun n => B n ≠ A n)
    (hs : ∀ i ∈ s, 0 < i) (ht : ∀ i ∈ t, Odd i) (hv : Relates b B s t c d) :
    {n | group s t c d B n ≠ 0}.Finite ∧ ∀ n, 0 < n → group s t c d A n = 0 := by
  have H := group_series hb hs ht c d B
  refine rigidity hr ?_ ?_ hq H.1 (H.rat hv)
  · have ht' (i) (hi : i ∈ t) : 0 < i :=
      Nat.pos_of_ne_zero (by have := ht i hi; rintro rfl; simp at this)
    filter_upwards [(stable_digit ha).mix hs c,(stable_reflect ha).mix ht' d] with p hp hp'
    intro h n hn
    unfold group
    rw [hp h n hn,hp' h n hn]
  have hg : Sparse fun n => digit B n ≠ digit A n := he.sub fun n _ h e => h (by simp [digit,e])
  have hf : Sparse fun n => reflect B n ≠ reflect A n := by
    refine (he.add (he.dilate 2)).sub ?_
    intro n _ h
    by_contra! hn
    exact h (by unfold reflect dil odds digit;rw [hn.1];split <;> simp_all only)
  refine ((sparse_mix hg s c).add (sparse_mix hf t d)).sub ?_
  intro n _ h
  by_contra! hh
  exact h (by unfold group;rw [hh.1,hh.2])

end PowerClasses
