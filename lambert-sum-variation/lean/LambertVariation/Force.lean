module

public import LambertVariation.Popular

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

def quota (k : ℕ) := 1/(1000*speed k*((k:ℝ)+1)^2)

theorem quota_pos (k : ℕ) : 0 < quota k := by
  have : 0 < speed k := by linarith [fast k]
  unfold quota
  positivity

variable {k R M P : ℕ} {S T : Finset ℕ} {V t x E η : ℝ}

theorem quota_check (k : ℕ) (ht : 1 ≤ t) (hs : Legal plain T 1 t)
    (hp : exp (5000*t) ≤ (P:ℝ)) (hx : 0 < x) (h : vol plain T*x*t ≤ 2)
    (ha : (P:ℝ) ≤ 4*(reservoir P V).card*(10*speed k*t)) :
    ((admissible T P).card:ℝ)*(k+1)*(k*quota k*x) < (reservoir P V).card := by
  have hk := Nat.cast_nonneg (α:=ℝ) k
  have hd : 0 < speed k := by linarith [fast k]
  have ht0 : 0 < t := by linarith
  have hp0 := (exp_pos _).trans_le hp
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (admissible_le ht hs hp) (by positivity : (0:ℝ) ≤ k+1))
    (by have := quota_pos k; positivity : (0:ℝ) ≤ k*quota k*x)) ?_
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < 4*(10*speed k*t))).mp
  refine lt_of_lt_of_le ?_ (ha.trans_eq (by ring))
  unfold quota
  field_simp
  nlinarith only [hp0,mul_nonneg hp0.le hk,
    mul_le_mul_of_nonneg_left h (mul_nonneg hp0.le hk)]

namespace Pattern

variable (A : Pattern k)

def witness (R M P : ℕ) (V : ℝ) :=
  ∃ c ∈ range (3*P), ∃ z ∈ range ((k+1)*R), ∃ x : Fin k → Fin R,
    total (point x) ≠ z ∧ ∀ j, (A.form c M z j).testAt (point x) ∈ reservoir P V

def indicator (P : ℕ) (V : ℝ) : Weight := fun n => mark (n ∈ reservoir P V)

theorem force (hrem : Removal) :
    ∃ η : ℝ, 0 < η ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 0 < R →
    ∀ (M P : ℕ) (V : ℝ) (c z : ℕ) (x : ℝ) (v : Fin k → Test (Fin k)),
      c ∈ range (3*P) → z ∈ range ((k+1)*R) → 0 < x →
      (1/x)^k ≤ (R:ℝ)*η →
      (k:ℝ)*quota k*x < (R:ℝ)*mean R (onDiag z (A.target P V M c)) →
      Ignores v → Uniform v R η →
      (∀ i y, A.onRows c M z (normed (indicator P V) x) i y ≤ v i y) →
      A.witness R M P V := by
  obtain ⟨δ,hδ,N,hd⟩ := hrem k A.many _ (quota_pos k)
  refine ⟨δ,hδ,N,?_⟩
  intro R hn hr M P V c z x v hc hz hx h1 h2 hv h3 h4
  let g := A.onRows c M z (normed (indicator P V) x)
  have hn' (i) (y) : 0 ≤ g i y := div_nonneg (mark_nn _) hx.le
  have hi : Ignores g := A.ignores c M z _
  by_contra h
  have hh : mean R (∏ i, g i) ≤ δ := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (R:ℝ))).mp
    refine le_trans (diag_bound hr ⟨0,by have := A.many;omega⟩ z (by positivity) ?_) h1
    intro y
    rw [eval_prod]
    by_cases he : total (point y) = z
    · rw [mark_yes he,one_mul]
      refine le_trans (prod_le_prod₀ (fun i _ => hn' i (point y)) (g:=fun _ => 1/x) ?_) ?_
      · intro i _
        apply div_le_div_of_nonneg_right _ hx.le
        unfold indicator mark
        split <;> norm_num
      · rw [prod_const,card_univ,Fintype.card_fin]
    · have hn'' : ¬∀ j, (A.form c M z j).testAt (point y) ∈ reservoir P V :=
        fun h' => h ⟨c,hc,z,hz,y,he,h'⟩
      obtain ⟨j,hj⟩ := not_forall.mp hn''
      have hj' : g j (point y) = 0 := by
        unfold g onRows normed indicator
        rw [mark_no hj,zero_div]
      rw [prod_eq_zero (mem_univ j) hj',mark_no he,zero_mul]
  obtain ⟨d,hdi,hdx,hde⟩ := hd R hn hr g v hi hv (fun i y => ⟨hn' i y,h4 i y⟩) h3 hh
  let w : Test (Fin k) := fun y => A.target P V M c y / x
  refine cannot_delete (w:=w) hr z hi hdi hn' ?_ ?_ hdx hde
  · intro y hy j
    simp only [g,onRows,normed,indicator,Linear.testAt,A.equation,hy,sub_self,
      mul_zero,zero_mul,add_zero,w,target]
  · have he : onDiag z w = fun y => onDiag z (A.target P V M c) y/x := by
      ext y
      exact (mul_div_assoc ..).symm
    rw [he,mean_div,← mul_div_assoc,lt_div_iff₀ hx]
    exact h2

end Pattern
end LambertVariation.Mesh
