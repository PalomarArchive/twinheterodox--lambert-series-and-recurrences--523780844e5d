module
public import FixedShifts.DivMean

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open PrimeWords.Screen CoprimeSums.Sieve Finset

variable {S : Finset ℕ} {B : ℕ → Finset ℕ} {X W s h k L : ℕ} {P : ℕ → Finset ℕ}

theorem adjust (hs : 1 ≤ s) (lo : span s h ≤ X) (H : Valid id B S) (f : Fits s 0 h B S)
    (p : ∀ i ∈ S, i.Prime) : Plan B S X := by
  refine ⟨H,p,fun T ht M a hm hu hf => ?_⟩
  exact size_estimate (budget hs (H.mono ht) (j:=0) (h:=h) (fun i hi => f i (ht hi)))
    (rem_bounds _).1 a hm ((span_step s h hs).trans (Nat.cast_le.mpr lo)) hu hf


theorem adjust_avoid (hs : 1 ≤ s) (lo : span s h ≤ X) (A : ℕ → Finset ℕ)
    (sm : ∀ p ∈ sites h W, 2 * #(A p) ≤ p)
    (lim : ∀ p ∈ sites h W, ∀ t, t < h → Z t < p → #(A p) ≤ s*(0+h-t)) :
    Plan (avoid A) (sites h W) X := by
  have hp (p) (h : p ∈ sites h W) := (site_iff.mp h).2.1
  apply adjust hs lo _ _ hp
  · refine ⟨fun i hi => (hp i hi).pos,?_,?_,?_⟩
    · intro i hi r hr
      obtain ⟨x,_,rfl⟩ := mem_image.mp hr
      exact neg_lt i x (hp i hi).pos
    · intro i hi
      have hx : 2 * #(avoid A i) ≤ i :=
        (Nat.mul_le_mul_left _ card_image_le).trans (sm i hi)
      have hpos := (hp i hi).pos
      simp only [p,id_eq]
      rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
      exact_mod_cast hx
    · intro i hi j hj hij
      exact (Nat.coprime_primes (hp i hi) (hp j hj)).mpr hij
  intro i hi
  have ht := (site_iff.mp hi).1
  exact ⟨ht.1,ht.2,fun t hh hu => card_image_le.trans (lim i hi t hh hu)⟩

theorem screened_at (hs : 1 ≤ s) (lo : span s h ≤ X) (size : ∀ k, 0 < k → #(P k) ≤ s) :
    Plan (avoid (banned s h P)) (sites h W) X := by
  apply adjust_avoid hs lo
  · intro p _
    have hu : ∀ k, k ∈ index s h p → k ≤ p/(2*s) := by
      intro k hk
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [mul_comm]
      exact (mem_filter.mp hk).2.1
    refine (Nat.mul_le_mul_left _ (index_limit hu size)).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  intro p _ t _ hp
  refine index_limit (fun k hk => ?_) size
  have hq := (mem_filter.mp hk).2.2
  have ht : t < h-k := lt_of_not_ge (fun hle => (hp.trans_le (hq.trans (Zmono hle))).false)
  omega

theorem cutoff {a t x p : ℕ}
    (ht : t ∈ Pool (avoid (banned s h P)) (sites h W) X W a)
    (hk : 0 < k) (hx : x ∈ P k) (hp : p ∈ outside W (t+x)) (hs : 1 ≤ s) :
    p ≤ 2*s*k ∨ Z (h-k) < p := by
  obtain ⟨hd,hw⟩ := mem_filter.mp hp
  obtain ⟨pr,hp',_⟩ := Nat.mem_primeFactors.mp hd
  by_contra! h'
  have hl : 2 < p := lt_of_le_of_lt (by nlinarith) h'.1
  have hj : k ≤ h := by
    by_contra! e
    have := h'.2
    rw [Nat.sub_eq_zero_of_le e.le,show Z 0 = 2 by rfl] at this
    omega
  have he := (site_iff (h:=h)).mpr
    ⟨⟨hl,h'.2.trans (Zmono (Nat.sub_le _ _))⟩,pr,hw⟩
  exact good_shift (mem_filter.mp ht).2.2 he
    (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hj⟩,h'.1.le,h'.2⟩,hx⟩) hp'

theorem translate_primes {t x : ℕ}
    (ht : t ∈ Pool (avoid (banned s h P)) (sites h W) X W 0)
    (hk : 0 < k) (hx : x ∈ P k) (hs : 1 ≤ s)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ W → p ≤ 2*s) (bound : x ≤ 2*s*k) (hu : t+x ≤ (2*X^2)^2) :
    (t+x).primeFactors ⊆ options 1 X s h k := by
  intro p hp
  obtain ⟨pr,hd,hh⟩ := Nat.mem_primeFactors.mp hp
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,(Nat.le_of_dvd (Nat.pos_of_ne_zero hh) hd).trans hu⟩,
    pr,pr.not_dvd_one,?_⟩
  by_cases hv : p ∣ W
  · by_cases hz : x = 0
    · exact Or.inl ((smooth p pr hv).trans (Nat.le_mul_of_pos_right _ hk))
    have pos := Nat.pos_of_ne_zero hz
    have h' := hv.trans (Nat.modEq_zero_iff_dvd.mp (mem_filter.mp ht).2.1)
    exact Or.inl ((Nat.le_of_dvd pos ((Nat.dvd_add_right h').mp hd)).trans bound)
  exact cutoff ht hk hx (mem_filter.mpr ⟨hp,hv⟩) hs

theorem height_bound (hl : s ≤ 2^L) (hs : 1 ≤ s) (k h : ℕ) (hi : X ≤ (span s h)^8) :
    (2*X^2)^2 ≤ (Z (h-k))^(2^(L+2*k+19)) := by
  refine le_trans ?_ (Nat.pow_le_pow_left (big_scale hl hs k h) 8 |>.trans_eq ?_)
  · rw [← pow_mul, mul_comm 2 8, pow_mul, mul_pow 2 _ 8, ← pow_mul (span s h), mul_comm 2 8, pow_mul (span s h)]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hi 2)) 2
  · rw [← pow_mul, show L+2*k+19=L+2*k+16+3 by omega,pow_add 2 (L+2*k+16) 3]
    rfl

def allowance (L k : ℕ) := 8*L+12*k+81

theorem prime_mass (W h k : ℕ) (hl : s ≤ 2^L) (hs : 1 ≤ s) (hi : X ≤ (span s h)^8) :
    ∑ p ∈ options W X s h k, (1:ℝ)/p ≤ allowance L k := by
  let J := options W X s h k
  let A := J.filter (fun p => 2 < p ∧ p ≤ 2*s*k)
  let D := J.filter (fun p => Z (h-k) < p)
  have cop : (J : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq he
    exact (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr he
  have hA := CoprimeSums.reciprocal_bands (L+k+1) 2 (by decide) A
    (fun _ hp _ hq ne => cop (mem_filter.mp hp).1 (mem_filter.mp hq).1 ne)
    (fun _ hp => ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2.trans (small_scale hl k)⟩)
  have hD := CoprimeSums.reciprocal_bands (L+2*k+19) (Z (h-k)) (Z_two _) D
    (fun _ hp _ hq ne => cop (mem_filter.mp hp).1 (mem_filter.mp hq).1 ne)
    (fun _ hp => ⟨(mem_filter.mp hp).2,(mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.trans
      (height_bound hl hs k h hi)⟩)
  have sub : J ⊆ {2} ∪ A ∪ D := by
    intro p hp
    have he := mem_filter.mp hp
    rcases he.2.2.2 with hh|hh
    · apply mem_union_left
      rcases (mem_Icc.mp he.1).1.eq_or_lt with h|h
      · exact mem_union_left _ (mem_singleton.mpr h.symm)
      exact mem_union_right _ (mem_filter.mpr ⟨hp,h,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hh⟩)
  let f := fun p : ℕ => (1:ℝ)/p
  have join (C E : Finset ℕ) : ∑ p ∈ C ∪ E, f p ≤ ∑ p ∈ C, f p + ∑ p ∈ E, f p := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by unfold f; positivity)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    ((join _ _).trans ((add_le_add_left (join _ _) _).trans ?_))
  rw [sum_singleton]
  unfold f allowance
  push_cast at *
  linarith

end FixedShifts.Screen
