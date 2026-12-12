module

public import SparseLambert.Plus

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem negative (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) :
    (∃ q : ℚ, (∑' e : ℕ, (a e:ℝ) / ((-(b:ℝ))^e-1)) = q) ↔ {e | a e ≠ 0}.Finite := by
  let f := fun i => if i%2 = 0 then a i else -a i
  let p := fun i => if i%2 = 0 then 0 else -a i
  have hf : Summable (mass f) := by
    have he : mass f = mass a := by
      funext i; unfold mass f;split <;> simp
    rwa [he]
  have hp : Summable (mass p) := by
    refine Summable.of_nonneg_of_le (mass_pos p) (fun i => ?_) ha
    unfold mass p
    split
    · simp;positivity
    simp
  obtain ⟨h₁,h₂⟩ := adjusted f p b hb hf hp
  have hv : value b (fun e => f e - doubled p e) = ∑' e : ℕ, (a e:ℝ) / ((-(b:ℝ))^e-1) := by
    rw [h₂];apply tsum_congr
    intro i
    rcases Nat.even_or_odd i with hi|hi
    · simp [hi.neg_pow,f,p,Nat.even_iff.mp hi]
    · have hn := Nat.odd_iff.mp hi
      rw [hi.neg_pow,mul_comm 2 i,pow_mul]
      simp only [f,p,hn,one_ne_zero,ite_false,Int.cast_neg]
      rw [identity _ _ (power b i hb (by omega)),← neg_add',neg_div,div_neg]
  rw [← hv,rational_iff b _ hb h₁]
  constructor
  · intro h
    obtain ⟨N,hN⟩ := h.bddAbove
    have hz : ∀ e > N, f e = doubled p e := by
      intro e he
      by_contra hx
      exact he.not_ge (hN (show e ∈ {j | f j - doubled p j ≠ 0} from sub_ne_zero.mpr hx))
    have hodd : ∀ e > N, e%2 = 1 → a e = 0 := by
      intro e he he'
      simpa [f,doubled,he'] using hz e he
    apply (Set.finite_Iic (2*N+1)).subset
    intro e he;rw [Set.mem_Iic]
    by_contra! ht
    have hpe : p (e/2) = 0 := by
      unfold p
      split
      · rfl
      rw [hodd _ (by omega) (by omega),neg_zero]
    apply he
    have hx := hz e (by omega)
    by_cases h₃ : e%2 = 0 <;> simpa [f,doubled,h₃,hpe] using hx
  · intro h
    apply finite_adjustment
    · exact h.subset (fun i hi hz => hi (by simp [f,show a i = 0 from hz]))
    exact h.subset (fun i hi hz => hi (by simp [p,show a i = 0 from hz]))

end SparseLambert
