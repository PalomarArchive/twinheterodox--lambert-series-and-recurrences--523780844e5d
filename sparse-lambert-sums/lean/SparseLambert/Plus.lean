module

public import SparseLambert.Doubling

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem finite_adjustment (a p : ℕ → ℤ) (ha : {e | a e ≠ 0}.Finite) (hp : {e | p e ≠ 0}.Finite) :
    {e | a e - doubled p e ≠ 0}.Finite := by
  obtain ⟨N,hN⟩ := ha.bddAbove
  obtain ⟨M,hM⟩ := hp.bddAbove
  apply (Set.finite_Iic (N+2*M+1)).subset
  intro i hi
  change a i - doubled p i ≠ 0 at hi
  rw [Set.mem_Iic]
  by_contra! hl
  have h₁ : a i = 0 := by
    by_contra h;have := hN (show i ∈ {e | a e ≠ 0} from h);omega
  have h₂ : p (i/2) = 0 := by
    by_contra h;have := hM (show i/2 ∈ {e | p e ≠ 0} from h);omega
  simp [h₁,h₂,doubled] at hi

theorem recover (a : ℕ → ℤ) (ha : Summable (mass a))
    (hf : {e | a e - doubled a e ≠ 0}.Finite) : {e | a e ≠ 0}.Finite := by
  obtain ⟨N,hN⟩ := hf.bddAbove
  have step' : ∀ e > N, mass a (2*e) = mass a e := by
    intro e he
    have h : a (2*e) - doubled a (2*e) = 0 := by
      by_contra hh
      have := hN (show 2*e ∈ {j | a j - doubled a j ≠ 0} from hh)
      omega
    rw [sub_eq_zero,doubled_even] at h
    have : 0 < e := by omega
    simp [mass,h,abs_mul]
    field_simp
  apply (Set.finite_Iic N).subset
  intro i hi
  rw [Set.mem_Iic]
  by_contra! hl
  have h : ∀ j, i+j ≤ 2^j*i ∧ mass a (2^j*i) = mass a i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,step' _ (by omega)]
      exact ⟨by omega,ih.2⟩
  have hpos : 0 < mass a i := by
    change a i ≠ 0 at hi
    have : 0 < i := by omega
    unfold mass;positivity
  obtain ⟨j,hj⟩ := Filter.eventually_atTop.1 (ha.tendsto_atTop_zero.eventually_lt_const hpos)
  exact (hj _ (show j ≤ 2^j*i from (Nat.le_add_left ..).trans (h j).1)).ne (h j).2

theorem plus (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) :
    (∃ q : ℚ, (∑' e : ℕ, (a (e+1):ℝ) / ((b:ℝ)^(e+1)+1)) = q) ↔ {e | a e ≠ 0}.Finite := by
  obtain ⟨h₁,h₂⟩ := adjusted a a b hb ha ha
  have he : Summable (fun e => (a e:ℝ)/((b:ℝ)^e-1)) := by
    have hh := convergence b a hb ha 0
    unfold term at hh
    simpa [kernel,div_eq_mul_inv] using hh
  rw [(he.sub (doubled_sum a b hb ha).summable).tsum_eq_zero_add] at h₂
  simp only [Nat.mul_zero,pow_zero,sub_self,div_zero,zero_add] at h₂
  have hv : value b (fun e => a e - doubled a e) =
      ∑' e : ℕ, (a (e+1):ℝ) / ((b:ℝ)^(e+1)+1) := by
    rw [h₂]
    apply tsum_congr
    intro e; rw [mul_comm 2 (e+1),pow_mul]
    exact identity _ _ (power b _ hb (by omega))
  rw [← hv,rational_iff b _ hb h₁]
  exact ⟨recover a ha, fun h => finite_adjustment a a h h⟩

end SparseLambert
