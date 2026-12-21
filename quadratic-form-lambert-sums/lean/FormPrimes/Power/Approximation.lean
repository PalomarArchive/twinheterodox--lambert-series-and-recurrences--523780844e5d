module

public import FormPrimes.Power.Template

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular
open PowerClasses.Modular.Frame

variable {A : Rules} {S : Finset ℕ} {p k : ℕ} {W : ℝ}

theorem allow_add (A : Rules) (p : ℕ) (S : Finset ℕ) (n : ℕ) :
    allow A ({p} ∪ S) n = allow A S n - hit A p n * allow A S n := by
  by_cases hn : (n:ZMod p) ∈ A p
  · simp [hit,allow,hn]
  · simp [hit,allow,hn]

theorem bulk_add (h : Disjoint {p} S) :
    bulk A ({p} ∪ S) = (1+2*rate A p)*bulk A S := by
  unfold bulk; rw [prod_union h,prod_singleton]

theorem local_error (H : LocalFactor A p) (G : Template A S)
    (h : Disjoint {p} S) (x y : G.L.I → ℂ)
    (hx : ∀ i, ‖x i-G.w i‖ ≤ bulk A S * (1/2)^(k+1))
    (hy : ∀ i, ‖y i-G.w i‖ ≤ bulk A S * (1/2)^k) (i : H.L.I × G.L.I) :
    ‖(cross H.L.spike x - cross H.c y) i - cross (H.L.spike-H.c) G.w i‖ ≤
      bulk A ({p} ∪ S) * (1/2)^(k+1) := by
  have hb := zero_le_one.trans (one_bulk A S)
  rcases i with ⟨i,j⟩
  change ‖H.L.spike i*x j-H.c i*y j-(H.L.spike i-H.c i)*G.w j‖ ≤ _
  rw [show H.L.spike i*x j-H.c i*y j-(H.L.spike i-H.c i)*G.w j =
    H.L.spike i*(x j-G.w j)-H.c i*(y j-G.w j) by ring,bulk_add h]
  by_cases hi : i = H.L.main
  · subst i
    rw [spike,ite_eq_left rfl,one_mul,H.mean]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rate_nn _ _)]
    refine (add_le_add (hx j) (mul_le_mul_of_nonneg_left (hy j) (rate_nn _ _))).trans_eq ?_
    rw [pow_succ]; ring
  rw [spike,ite_eq_right hi,zero_mul,zero_sub,norm_neg,norm_mul]
  refine (mul_le_mul (H.small i) (hy j) (norm_nonneg _) (by norm_num)).trans ?_
  rw [pow_succ]
  have h' := mul_nonneg (rate_nn A p) (show 0 ≤ bulk A S * (1/2)^k by positivity)
  linarith

theorem approximate (h : Fit A S) (hw : 1 ≤ W) (hs : ∀ p ∈ S, (p:ℝ) ≤ W) :
    ∃ G : Template A S, ∀ k : ℕ, Nonempty (Bounds G (W^k) (bulk A S * (1/2)^k)) := by
  have hw0 := zero_le_one.trans hw
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨bare A,fun k => blank A (one_le_pow₀ hw)
      (mul_nonneg (zero_le_one.trans (one_bulk A ∅)) (by positivity))⟩
  | @insert p S hp ih =>
    have hi : Disjoint {p} S := disjoint_singleton_left.mpr hp
    have hp' : p ∈ insert p S := mem_insert_self ..
    have ht := h.sub (subset_insert p S)
    have hf := h.sub (singleton_subset_iff.mpr hp')
    have hd := sep hf.primes ht.primes hi
    obtain ⟨H⟩ := local_factor h hp'
    obtain ⟨G,hg⟩ := ih ht (fun q hq => hs q (mem_insert_of_mem hq))
    have hw' := hs p hp'
    rw [← singleton_union]
    refine ⟨attach H G hi hd hf,fun k => ?_⟩
    cases k with
    | zero =>
      rw [pow_zero,pow_zero,mul_one]
      exact crude _ (by rw [singleton_union]; exact h)
    | succ k =>
      obtain ⟨R⟩ := hg (k+1)
      obtain ⟨D⟩ := hg k
      have hh := H.eval.relax hw'
      have hh' := H.L.const (R:=1) le_rfl
      have hn (n : ℕ) : 0 ≤ hit A p n := mark_nn _
      have hu := hh'.mul R.upper hi hd
      have hl := hh'.mul R.lower hi hd
      have hdu := hh.mul D.upper hi hd
      have hdl := hh.mul D.lower hi hd
      rw [one_mul (W^(k+1))] at hu hl
      rw [← pow_succ'] at hdu hdl
      refine ⟨⟨1*R.u-hit A p*D.l,1*R.l-hit A p*D.u,
        cross H.L.spike R.x - cross H.c D.y,cross H.L.spike R.y - cross H.c D.x,
        ?_,?_,hu.sub hdl,hl.sub hdu,local_error H G hi _ _ R.above D.below,
        local_error H G hi _ _ R.below D.above⟩⟩
      · intro n
        rw [allow_add,one_mul]
        exact sub_le_sub (R.high n) (mul_le_mul_of_nonneg_left (D.low n) (hn n))
      · intro n
        rw [allow_add,one_mul]
        exact sub_le_sub (R.low n) (mul_le_mul_of_nonneg_left (D.high n) (hn n))

end Modular

end PowerClasses
