module

public import PowerClasses.Span

@[expose] public section
noncomputable section
namespace PowerClasses.Layers
open Finset Polynomial Filter
open scoped Classical

variable {a g : ℕ → ℤ} {P Q : R[X]} {s t : Finset ℕ} {c d : ℕ → ℤ} {r : ℕ}

theorem Tracks.read (h : Tracks a P) (hg : Tracks g P) {n : ℕ} (hn : 0 < n) : a n = g n := by
  obtain ⟨k,t,ht,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hy : (a (2^k*t) : ℂ) = g (2^k*t) := by
    rw [← at_odd ht,← at_odd ht,← h,← hg]
  rw [he]
  exact_mod_cast hy

theorem Tracks.Dmul (h : Tracks a P) (ht : ∀ j ∈ t, Odd j) (d : ℕ → ℤ) :
    Tracks (mix t d a) (C (D t d)*P) := by
  intro i;rw [coeff_C_mul,h,D_mul ht]

theorem tail_zero (hf : {n | a n ≠ 0}.Finite) :
    ∃ N, ∀ i, N ≤ i → layer a i = 0 := by
  obtain ⟨N,hN⟩ := hf.bddAbove
  refine ⟨N,fun i hi => ?_⟩
  ext n
  by_cases hn : Odd n
  · have h0 : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hn
    have hh : a (2^i*n) = 0 := by
      by_contra hh
      have hl : i < 2^i*n := (Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_right _ h0)
      exact (not_le.mpr hl) ((hN hh).trans hi)
    simp [at_odd hn,hh]
  simp [at_even hn]

theorem finite_track (hf : {n | a n ≠ 0}.Finite) : ∃ P : R[X], Tracks a P := by
  obtain ⟨N,hN⟩ := tail_zero hf
  refine ⟨∑ i ∈ range N, C (layer a i)*X^i,fun i => ?_⟩
  by_cases hi : i < N
  · simp [hi]
  simp [hi,hN i (le_of_not_gt hi)]

theorem mix_eq {n : ℕ} (h : ∀ k ≤ n, a k = g k) (s : Finset ℕ) (c : ℕ → ℤ) :
    mix s c a n = mix s c g n := by
  unfold mix
  exact sum_congr rfl (fun i _ => by simp [dil,h _ (Nat.div_le_self _ _)])

theorem diff_eq {n : ℕ} (h : ∀ k ≤ n, a k = g k) (r : ℕ) :
    ∀ k ≤ n, difference r a k = difference r g k := by
  intro k hk
  simp [difference,dil,h k hk,h _ ((Nat.div_le_self ..).trans hk)]

theorem action (ht : ∀ j ∈ t, Odd j)
    (hm : ∀ {a : ℕ → ℤ} {P : R[X]}, Tracks a P → Tracks (mix s c a) (Q*P))
    (he : Q+C (D t d) = 2*(1-X)*(1-X^r)*C (D t d))
    (a : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    mix s c a n + mix t d a n = mix t d (fun j => 2*difference 1 (difference r a) j) n := by
  let g (i : ℕ) := if i ≤ n then a i else 0
  have hfg : {k | g k ≠ 0}.Finite :=
    (Set.finite_Iic n).subset (fun k hk => by by_contra h; exact hk (ite_eq_right h))
  obtain ⟨P,hP⟩ := finite_track hfg
  have hl := (hm hP).add (hP.Dmul ht d)
  rw [← add_mul,he] at hl
  have hr := (((hP.diff r).diff 1).twice).Dmul ht d
  rw [pow_one,show C (D t d) * (2*((1-X)*((1-X^r)*P))) =
    2*(1-X)*(1-X^r)*C (D t d)*P by ring] at hr
  have he' : ∀ i ≤ n, a i = g i := fun i hi => (ite_eq_left hi).symm
  have hv : ∀ i ≤ n, 2*difference 1 (difference r a) i = 2*difference 1 (difference r g) i :=
    fun i hi => by rw [diff_eq (diff_eq he' r) 1 i hi]
  rw [mix_eq he',mix_eq he',mix_eq (a:=fun i => 2*difference 1 (difference r a) i)
    (g:=fun i => 2*difference 1 (difference r g) i) hv]
  exact hl.read hr hn

end PowerClasses.Layers
