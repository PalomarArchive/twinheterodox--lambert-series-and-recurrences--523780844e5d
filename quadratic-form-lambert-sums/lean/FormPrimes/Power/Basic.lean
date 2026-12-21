module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PowerClasses
open Polynomial

/-- Index zero contributes zero regardless of the value of A there. -/
def L (b : ℝ) (A : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if A n then 1 / (b^n - 1) else 0

/-- The common support in one period, for those odd parts with at least one selected level. -/
def Pattern (A : ℕ → Bool) (r : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.range r ∧ 0 ∈ S ∧
  (∀ n : ℕ, 0 < n → A (2^r*n) = A n) ∧
  ∀ t : ℕ, Odd t → ∀ i < r, (A (2^i*t) = true ↔ A t = true ∧ i ∈ S)

-- Proofs

private abbrev V := ℕ → ℚ

private def ind (A : ℕ → Bool) (n : ℕ) : ℚ := if n ≠ 0 ∧ A n then 1 else 0

private def oddPart (A : ℕ → Bool) (n : ℕ) : ℚ := if Odd n then ind A n else 0

private def D : Module.End ℚ V where
  toFun f n := if 2 ∣ n then f (n/2) else 0
  map_add' f g := by ext n; by_cases h : 2 ∣ n <;> simp [h]
  map_smul' q f := by ext n; by_cases h : 2 ∣ n <;> simp [h]

private theorem times (i t : ℕ) (f : V) : (D^i) f (2^i*t) = f t := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ' (2:ℕ),mul_assoc]
    simpa [D] using ih

private theorem extra (i j t : ℕ) (h : Odd t) (hlt : j < i) (f : V) :
    (D^i) f (2^j*t) = 0 := by
  induction j generalizing i with
  | zero =>
    obtain _|i := i
    · omega
    rw [pow_succ',mul_apply_eq_comp,pow_zero,one_mul]
    simp [D,h.not_two_dvd_nat]
  | succ j ih =>
    obtain _|i := i
    · omega
    rw [pow_succ',mul_apply_eq_comp,pow_succ' (2:ℕ),mul_assoc]
    simpa [D] using ih (i:=i) (by omega)

private theorem oddshift (i k t : ℕ) (h : Odd t) (A : ℕ → Bool) :
    (D^i) (oddPart A) (2^k*t) = if i = k then ind A t else 0 := by
  rcases lt_trichotomy i k with hlt|rfl|hgt
  · rw [ite_eq_right hlt.ne]
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_lt hlt
    rw [ha,show i+a+1 = i+(a+1) by omega,pow_add,mul_assoc,times]
    have he : 2 ∣ 2^(a+1)*t := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    exact ite_eq_right fun ho => ho.not_two_dvd_nat he
  · rw [times];simp [oddPart,h]
  · rw [extra _ _ _ h hgt];simp [hgt.ne']

private theorem odd_decomp (n : ℕ) (hn : n ≠ 0) : ∃ k t : ℕ, Odd t ∧ n = 2^k*t := by
  obtain ⟨k,t,ht,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by decide)
  exact ⟨k,t,by rw [Nat.odd_iff];omega,h⟩

private theorem block {A : ℕ → Bool} {r : ℕ} {S : Finset ℕ} (h : Pattern A r S) :
    (1 - D^r) (ind A) = (aeval D (∑ i ∈ S, (X:ℚ[X])^i)) (oddPart A) := by
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_pow,aeval_X,LinearMap.sub_apply,one_apply_eq_self]
  funext n
  rw [Finset.sum_apply, Pi.sub_apply]
  by_cases hn : n = 0
  · subst n
    have z (f : V) (i : ℕ) : (D^i) f 0 = f 0 := by simpa using times i 0 f
    simp [z,oddPart]
  obtain ⟨k,t,ht,rfl⟩ := odd_decomp n hn
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
  simp_rw [oddshift _ k t ht]
  by_cases hk : k < r
  · rw [extra _ _ _ ht hk,sub_zero]
    by_cases hs : k ∈ S
    · rw [Finset.sum_eq_single_of_mem k hs (fun i _ hi => by simp [hi])]
      simp [ind,hn,ht0.ne',h.2.2.2 t ht k hk,hs]
    · rw [Finset.sum_eq_zero (fun i hi => by
        have : i ≠ k := by rintro rfl; contradiction
        simp [this])]
      simp [ind,h.2.2.2 t ht k hk,hs]
  · rw [Finset.sum_eq_zero (fun i hi => by
      have : i < r := Finset.mem_range.mp (h.1 hi)
      simp [show i ≠ k by omega])]
    obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
    rw [e,pow_add,mul_assoc,times]
    have hp : 0 < 2^a*t := by positivity
    simp [ind, (show 0 < 2^r*(2^a*t) by positivity).ne',hp.ne', h.2.2.1 _ hp]

private theorem cancel {r : ℕ} (hr : 0 < r) (f g : V)
    (e : (1-D^r) f = (1-D^r) g) : ∀ n : ℕ, 0 < n → f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have h := congrFun e n
    simp only [LinearMap.sub_apply,one_apply_eq_self,Pi.sub_apply] at h
    obtain ⟨k,t,ht,rfl⟩ := odd_decomp n hn.ne'
    by_cases hk : k < r
    · simpa only [extra _ _ _ ht hk,sub_zero] using h
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
    rw [pow_add,mul_assoc] at hn h ⊢
    rw [times,times] at h
    have hp : 0 < 2^a*t := Nat.pos_of_ne_zero (fun hf => by rw [hf,mul_zero] at hn;omega)
    have big : 1 < (2:ℕ)^r := one_lt_pow₀ (by decide) hr.ne'
    rw [ih _ (by simpa [pow_add,mul_assoc] using Nat.mul_lt_mul_of_pos_right big hp) hp] at h
    exact sub_left_inj.mp h

private theorem decode {A : ℕ → Bool} {r : ℕ} {S : Finset ℕ} (hr : 0 < r)
    (h : Pattern A r S) (Q : ℚ[X]) (hq : (∑ i ∈ S, (X:ℚ[X])^i)*Q = 1-X^r) :
    ∀ n : ℕ, 0 < n → (aeval D Q) (ind A) n = oddPart A n := by
  apply cancel hr
  let P : ℚ[X] := ∑ i ∈ S, X^i
  have eq : aeval D Q * aeval D P = 1-D^r := by
    rw [← map_mul, mul_comm Q P, show P*Q=1-X^r from hq, map_sub, map_one, map_pow, aeval_X]
  have comm : (1-D^r) * aeval D Q = aeval D Q * (1-D^r) := by
    have e : aeval D (1-X^r : ℚ[X]) = 1 - D^r := by rw [map_sub,map_one,map_pow,aeval_X]
    rw [← e, ← map_mul, ← map_mul, mul_comm]
  rw [← mul_apply_eq_comp, comm, mul_apply_eq_comp, block h, ← mul_apply_eq_comp, eq]

private def term (b : ℝ) (f : V) (n : ℕ) : ℝ := (f n : ℝ) / (b^n-1)

private theorem positive (b : ℝ) (hb : 2 ≤ b) (A : ℕ → Bool) :
    HasSum (term b (ind A)) (L b A) := by
  have e : (fun n : ℕ => if A n then 1 / (b^n - 1) else (0:ℝ)) = term b (ind A) := by
    funext n
    by_cases hn : n = 0 <;> by_cases h : A n = true <;> simp [term,ind,hn,h]
  unfold L
  rw [e]
  apply Summable.hasSum
  have hb1 : 1 < b := by linarith
  have geom := (summable_geometric_of_lt_one (by positivity : 0 ≤ b⁻¹)
    (inv_lt_one_of_one_lt₀ hb1)).mul_left 2
  refine Summable.of_nonneg_of_le ?_ ?_ geom
  · intro n
    have h := one_le_pow₀ hb1.le (n:=n)
    unfold term ind
    split <;> push_cast <;> exact div_nonneg (by norm_num) (by linarith)
  intro n
  by_cases hn : n = 0
  · simp [term,hn]
  have h : 2 ≤ b^n := hb.trans (by simpa using pow_le_pow_right₀ hb1.le (show 1 ≤ n by omega))
  unfold term ind
  split
  · push_cast
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · simp only [Rat.cast_zero, zero_div]
    positivity

private theorem shift (b : ℝ) (f : V) {v : ℝ} (h : HasSum (term (b^2) f) v) :
    HasSum (term b (D f)) v := by
  have inj : Function.Injective (fun n : ℕ => 2*n) := by
    intro i j e
    dsimp at e
    omega
  refine (inj.hasSum_iff (f:=term b (D f)) ?_).mp ?_
  · intro x hx
    have hd : ¬ 2 ∣ x := fun ⟨k,e⟩ => hx ⟨k,e.symm⟩
    simp [term,D,hd]
  apply h.congr_fun
  intro n
  simp [Function.comp_apply,term,D,pow_mul]

private theorem powers (b : ℝ) (hb : 2 ≤ b) (A : ℕ → Bool) (i : ℕ) :
    HasSum (term b ((D^i) (ind A))) (L (b^(2^i:ℕ)) A) := by
  induction i generalizing b with
  | zero => simpa using positive b hb A
  | succ i ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ' (2:ℕ),pow_mul]
    exact shift _ _ (ih (b^2) (by nlinarith))

-- Target
/-- With no selected odd exponent the two signs give equal sums. -/
theorem odd_free (b : ℝ) (A : ℕ → Bool) (h : ∀ n : ℕ, Odd n → A n = false) :
    L (-b) A = L b A := by
  apply tsum_congr
  intro n
  rcases Nat.even_or_odd n with he|ho
  · rw [he.neg_pow]
  · simp [h n ho]

private theorem expansion (Q : ℚ[X]) (A : ℕ → Bool) (n : ℕ) :
    (aeval D Q) (ind A) n = ∑ i ∈ Q.support, Q.coeff i * ((D^i) (ind A)) n := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X, LinearMap.sum_apply, Finset.sum_apply,
    mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]

private theorem odd_sum (b : ℝ) (hb : 2 ≤ b) {A : ℕ → Bool} {r : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (h : Pattern A r S) (Q : ℚ[X]) (hq : (∑ i ∈ S, (X:ℚ[X])^i)*Q = 1-X^r) :
    HasSum (term b (oddPart A)) (∑ i ∈ Q.support, (Q.coeff i:ℝ) * L (b^(2^i:ℕ)) A) := by
  apply (hasSum_sum (s:=Q.support) (f:=fun i n => (Q.coeff i:ℝ) * term b ((D^i) (ind A)) n)
    (fun i _ => (powers b hb A i).mul_left _)).congr_fun
  intro n
  by_cases hn : n = 0
  · simp [term,hn]
  unfold term
  rw [← decode hr h Q hq n (by omega), expansion]
  push_cast
  rw [div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem flip (x : ℝ) (hx : 1 < x) :
    1/(x-1)-2*(1/(x-1))+2*(1/(x^2-1)) = 1/(-x-1) := by
  have h₁ : x-1 ≠ 0 := by linarith
  have h₂ : x^2-1 ≠ 0 := by nlinarith
  have h₃ : -x-1 ≠ 0 := by linarith
  field_simp
  ring

-- Target
/-- The common polynomial yields a rational relation with coefficient one at the negative base. -/
theorem relation (b : ℝ) (hb : 2 ≤ b) (A : ℕ → Bool) (r : ℕ) (hr : 0 < r)
    (S : Finset ℕ) (h : Pattern A r S) (Q : ℚ[X]) (hq : (∑ i ∈ S, (X:ℚ[X])^i)*Q = 1-X^r) :
    L (-b) A - L b A + 2 * ∑ i ∈ Q.support, (Q.coeff i:ℝ) *
      (L (b^(2^i:ℕ)) A - L ((b^2)^(2^i:ℕ)) A) = 0 := by
  have o₁ := odd_sum b hb hr h Q hq
  have o₂ := odd_sum (b^2) (by nlinarith) hr h Q hq
  have total := ((positive b hb A).sub (o₁.mul_left 2)).add (o₂.mul_left 2)
  have signed := total.congr_fun (g:=fun n : ℕ => if A n then 1 / ((-b)^n - 1) else 0)
  have identity : L (-b) A = _ := (signed (by
    intro n
    by_cases ha : A n = true
    · rcases Nat.even_or_odd n with he|ho
      · by_cases hn : n = 0 <;>
          simp [term,ind,oddPart,hn,ha,he.neg_pow,Nat.not_odd_iff_even.mpr he]
      · have hn : n ≠ 0 := fun e => by simp [e] at ho
        have p : (b^2)^n = (b^n)^2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]
        simpa [term,ind,oddPart,hn,ha,ho,ho.neg_pow,p] using
          (flip (b^n) (one_lt_pow₀ (by linarith) hn)).symm
    · simp [term,ind,oddPart,ha])).tsum_eq
  rw [identity]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring

end PowerClasses
