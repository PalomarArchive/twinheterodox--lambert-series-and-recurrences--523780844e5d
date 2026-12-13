module

public import PrimeClasses.Envelope

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
variable {ι : Type} [Fintype ι]

open PrimePowersLambert
open PrimeProducts (Node envelope envelope_sum)
variable (C : ι → Set ℕ)

structure Window (S : Finset Node) (c : Node) (K J Y : ℕ) (m : Node → ℕ) : Prop where
  size : ∀ t ∈ S, m t ≤ Y^2
  early : ∀ k, 0 < k → k ≤ K → ∀ i ∈ S, ∀ j ∈ S, projection k i = projection k j →
    counts C (m i+k) = counts C (m j+k)
  other : ∀ i ∈ S, ∀ k, K < k → k ≤ J → ¬(i = c ∧ k = K+1) →
    ∀ l, counts C (m i+k) l ≤ J

def markedValue (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (m : Node → ℕ) (K : ℕ) (c : Node) : ℝ :=
  (c.2.2:ℝ) * (form I z (counts C (m c+(K+1))):ℝ)

theorem isolate {I : Finset (ι → ℕ)} {z : (ι → ℕ) → ℤ} {d b K J y e : ℕ}
    {S : Finset Node} {m : Node → ℕ} {c : Node}
    (hd : ∀ j ∈ I, deg j ≤ d) (hb : 2 ≤ b) (hj : 0 < J)
    (hy : K+1 ≤ y) (he : 4*y ≤ 2^e) (hk : K + 2*(e*d) ≤ J)
    (hw : Window C S c K J (2^y) m) (hc : c ∈ S) (hs : bounded K S) (k : ℕ) :
    |(b:ℝ)^(K+1) * block C b I z S m (k+K) -
      (if k=0 then markedValue C I z m K c else 0)| ≤
      S.card * (mass I z * (J:ℝ)^d) * envelope d k := by
  have hv : (if k=0 then markedValue C I z m K c else 0) =
      ∑ t ∈ S, if t=c ∧ k=0 then markedValue C I z m K c else 0 := by
    by_cases h : k=0 <;> simp [h,hc]
  have hm : 0 ≤ mass I z := sum_nonneg fun _ _ => abs_nonneg _
  rw [hv,block,mul_sum,← sum_sub_distrib,mul_assoc (S.card:ℝ),← nsmul_eq_mul,← sum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun t ht => ?_
  have hscale : (b:ℝ)^(K+1) * ((t.2.2:ℝ) * term C b I z (m t) (k+K)) =
      (t.2.2:ℝ) * (form I z (counts C (m t+(k+K+1))):ℝ) * ((b:ℝ)⁻¹)^k := by
    rw [term,show k+K+1 = k+(K+1) by omega,pow_add ((b:ℝ)⁻¹),inv_pow _ (K+1)]
    field_simp
  rw [hscale]
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    simp only [zero_add,pow_zero,mul_one,markedValue,sub_self,abs_zero]
    unfold envelope;positivity
  have hsign : |(t.2.2:ℝ)| = 1 := by exact_mod_cast (hs t ht).2
  rw [sub_zero,abs_mul,abs_mul,hsign,one_mul,abs_of_nonneg (by positivity : 0 ≤ ((b:ℝ)⁻¹)^k)]
  exact envelope_bound C I z d b K J k y e _ hd hb hj hy he hk (hw.size t ht)
    (fun h' => hw.other t ht _ (by omega) h' (fun hh => h ⟨hh.1,by omega⟩))

variable {C}

theorem near_multiple (sep : separated C) {I : Finset (ι → ℕ)} {z : (ι → ℕ) → ℤ} {d b K J y e : ℕ}
    {S : Finset Node} {m : Node → ℕ} {c : Node}
    (hd : ∀ j ∈ I, deg j ≤ d) (hb : 2 ≤ b) (hj : 0 < J)
    (hy : K+1 ≤ y) (he : 4*y ≤ 2^e) (hk : K + 2*(e*d) ≤ J)
    (hw : Window C S c K J (2^y) m) (hc : c ∈ S) (hs : bounded K S)
    (ha : ∀ k, 0 < k → k ≤ K → balanced k S)
    (hi : ∀ n, ∃ w : ℤ, series C b I z n = w) :
    ∃ w : ℤ, |(b:ℝ)^(K+1)*w - markedValue C I z m K c| ≤
      S.card * (mass I z * (J:ℝ)^d) * ∑' k, envelope d k := by
  have h₀ (k) (hl : k < K) : block C b I z S m k = 0 :=
    cancel C _ _ _ _ _ _ (ha (k+1) (by omega) hl)
      (fun _ hu _ hv => hw.early _ (by omega) hl _ hu _ hv)
  obtain ⟨w,hh⟩ := surviving sep b I z S m K hb hi h₀
  refine ⟨w,?_⟩
  have ht := (hh.mul_left ((b:ℝ)^(K+1))).sub (hasSum_ite_eq (0:ℕ) (markedValue C I z m K c))
  rw [← Real.norm_eq_abs]
  apply ht.norm_le_of_bounded ((envelope_sum d).hasSum.mul_left _)
  intro k
  rw [Real.norm_eq_abs]
  exact isolate C hd hb hj hy he hk hw hc hs k

end PrimeClasses
