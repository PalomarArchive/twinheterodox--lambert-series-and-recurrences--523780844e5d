module

public import FormPrimes.Splitting
public import FormPrimes.Power.Findings

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

open Filter PowerClasses

abbrev Test := Form × Bool × ℕ × ℤ × ℤ

/-- A third component k gives modulus k+1, so zero removes the restriction. -/
def answers (w : Test) (n : ℕ) :=
  represents w.1 w.2.1 (w.2.2.1+1) w.2.2.2.1 w.2.2.2.2 n

def Selected (A : ℕ → Bool) :=
  ∃ (m : ℕ) (s : Finset Test), 0 < m ∧
    ∀ n k : ℕ, 0 < n → 0 < k → n ≡ k [MOD m] →
      (∀ w ∈ s, answers w n ↔ answers w k) → A n = A k

variable {F : Filter ℕ} {ι : Type} {s : Finset ι} {j : ι → ℕ}
  {A B : ι → ℕ → Bool} {b : ℕ} {C : ℝ}

theorem test_repeat (h : ChebSplit F) (hc : Cyclotomic F) (hr : NarrowRay F) (w : Test) :
    ∀ᶠ p : ℕ in F, ∀ n : ℕ, answers w n ↔ answers w (p^2*n) := by
  obtain ⟨Q,t,k,r,s⟩ := w
  let m : ℤ := k+1
  have hm : m ≠ 0 := by unfold m;omega
  by_cases hd : disc Q = 0
  · obtain ⟨e,f,r',s',he⟩ := axis_case Q hd t m r s
    have hf : ∀ᶠ p : ℕ in F, f ≠ 0 → ¬(p:ℤ) ∣ f := by
      by_cases hn : f = 0
      · exact Eventually.of_forall (fun _ h' => (h' hn).elim)
      exact (h.avoid hn).mono (fun _ hh _ => hh)
    filter_upwards [h.2.1,h.avoid hm,hf,hc m hm] with p hp hv hu hz
    intro n
    change represents Q t m r s n ↔ represents Q t m r s (↑(p^2*n : ℕ))
    rw [he,he,Nat.cast_mul,Nat.cast_pow]
    exact step_axis (Nat.prime_iff_prime_int.mp hp) hv hu hz
  filter_upwards [h.2.1,h.avoid (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hd),
    ray_norm hr hc hd hm] with p hp hv hu
  intro n
  obtain ⟨u,v,he,h1,h2⟩ := hu
  have hs (z : ℤ) :=
    prime_invariance Q p u v m r s z t (Nat.prime_iff_prime_int.mp hp) hv he h1 h2
  change represents Q t m r s n ↔ represents Q t m r s (↑(p^2*n : ℕ))
  rw [Nat.cast_mul,Nat.cast_pow,sq,mul_assoc]
  exact (hs _).trans (hs _)

theorem selection_repeat (h : ChebSplit F) (hc : Cyclotomic F) (hr : NarrowRay F)
    {D : ℕ → Bool} (hd : Selected D) :
    ∀ᶠ p : ℕ in F, ∀ n : ℕ, 0 < n → D (p^2*n) = D n := by
  obtain ⟨m,t,hm,he⟩ := hd
  have ht : ∀ᶠ p : ℕ in F, ∀ w ∈ t, ∀ n : ℕ, answers w n ↔ answers w (p^2*n) :=
    (eventually_all_finset t).mpr (fun w _ => test_repeat h hc hr w)
  filter_upwards [ht,h.2.1,hc m (by positivity)] with p hp hpr hz
  intro n hn
  apply he _ _ (Nat.mul_pos (pow_pos hpr.pos 2) hn) hn _ (fun w hw => (hp w hw n).symm)
  apply Int.natCast_modEq_iff.mp
  simpa [sq] using ((hz.mul hz).mul_right (n:ℤ))

theorem common (h : ChebSplit F) (hc : Cyclotomic F) (hr : NarrowRay F)
    (ha : ∀ i ∈ s, Selected (A i)) : Common s A :=
  h.2.2 _ ((eventually_all_finset s).mpr fun i hi => selection_repeat h hc hr (ha i hi))

theorem cancellation (H : LargeSieve C) (hC : 1 ≤ C) (h : ChebSplit F)
    (hc : Cyclotomic F) (hr : NarrowRay F) (hb : 2 ≤ b) (hj : ∀ i ∈ s, 0 < j i)
    (ha : ∀ i ∈ s, Selected (A i)) (c : ι → ℚ) :
    (RatVal (combination b s j c A) ↔ ∀ n : ℕ, 0 < n → weight s j c A n = 0) ∧
    (RatVal (combination b s j c A) → combination b s j c A = 0) := by
  have hf (hy : RatVal (combination b s j c A)) :=
    (rational_effect hb (polynomial_search H hC hb (by decide : 0 < 2))
      (common h hc hr ha) hj (fun i _ => Sparse.none (by simp)) hy).2
  refine ⟨⟨hf,fun hw => ⟨0,?_⟩⟩,fun hy => zero_of_weight hb hj (hf hy)⟩
  rw [zero_of_weight hb hj hw,Rat.cast_zero]

theorem edited (H : LargeSieve C) (hC : 1 ≤ C) (h : ChebSplit F)
    (hc : Cyclotomic F) (hr : NarrowRay F) (hb : 2 ≤ b) (hj : ∀ i ∈ s, 0 < j i)
    (ha : ∀ i ∈ s, Selected (A i)) (he : ∀ i ∈ s, Sparse fun n => B i n ≠ A i n)
    (c : ι → ℚ) :
    RatVal (combination b s j c B) ↔ ∀ᶠ n in atTop, weight s j c B n = 0 :=
  ⟨fun hy => (rational_effect hb (polynomial_search H hC hb (by decide : 0 < 2))
    (common h hc hr ha) hj he hy).1, rational_of_eventual hb hj⟩
end FormPrimes
