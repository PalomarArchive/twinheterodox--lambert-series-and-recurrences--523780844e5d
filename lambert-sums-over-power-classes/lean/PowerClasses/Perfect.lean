module

public import PowerClasses.Edits

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Polynomial
open scoped Classical

def powers (r n : ℕ) : Bool := decide (∃ k : ℕ, n = k^r)

variable {a : ℕ → ℤ} {A B : ℕ → Bool} {S : Finset ℕ} {b r j : ℕ}

theorem small_value (h : {n | a n ≠ 0}.Finite) (b : ℕ) : ∃ q : ℚ, value b a = q := by
  refine ⟨∑ n ∈ h.toFinset, (a n:ℚ)/((b:ℚ)^n-1),?_⟩
  unfold value
  rw [tsum_eq_sum (s:=h.toFinset)]
  · push_cast;rfl
  intro n hn
  have hh : a n = 0 := by by_contra hh;exact hn (h.mem_toFinset.mpr hh)
  simp [hh]

theorem generated_odds (hb : 2 ≤ b) (hj : 0 < j) (hf : {n | remainder B r n ≠ 0}.Finite) :
    Generated b B (value (b^j) (odds B)) := by
  have hp : 2 ≤ b^j := hb.trans (by simpa using pow_le_pow_right₀ (by omega : 1 ≤ b) hj)
  have hz : 0 < 2^r := by positivity
  have h := ((digitSeries hp B).add ((plusSeries hp B hz).scale (-1))).add
    ((oddsSeries hp B).scale (-1))
  have hv : (fun n => digit B n + -1*dil (2^r) (digit B) n + -1*odds B n) = remainder B r := by
    ext n;simp [remainder,Layers.difference,sub_eq_add_neg]
  obtain ⟨q,hq⟩ := small_value hf (b^j)
  have he := h.val
  rw [hv,hq,plus,Nat.cast_pow,← pow_mul] at he
  have hm := ((Generated.base (b:=b) (A:=B) hj).sub
    (Generated.base (Nat.mul_pos hj hz))).sub (Generated.rat q)
  convert hm using 1
  push_cast at he
  linarith

theorem edits_dependent (hb : 2 ≤ b) (hf : {n | remainder B r n ≠ 0}.Finite) :
    ¬ Joint b B := by
  apply Generated.dependent
  have h0 : Generated b B (L b B) := by
    simpa using Generated.base (b:=b) (A:=B) (i:=1) (by decide)
  have h1 : Generated b B (value b (odds B)) := by
    simpa using generated_odds hb (j:=1) (by decide) hf
  have h2 := generated_odds hb (j:=2) (by decide) hf
  have h := ((digitSeries hb B).add ((oddsSeries hb B).scale (-2))).add
    (((oddsSeries (b:=b^2) (by nlinarith) B).dilate (by decide)).scale 2)
  have he := (signedSeries hb B).val
  rw [← he]
  convert (h0.sub (h1.scale 2)).add (h2.scale 2) using 1
  change value b (fun n => digit B n + -2*odds B n + 2*dil 2 (odds B) n) = _
  rw [h.val]
  push_cast;ring

theorem restricted_iff (hb : 2 ≤ b) (hr : 0 < r) (hq : searchFor b r)
    (ha : Classes A r) (hp : Layers.mask A r = C (Layers.O A))
    (h : Restricted A B S) : Joint b B ↔ Changing B r := by
  constructor
  · exact fun hj => of_not_not fun hc => edits_dependent hb (h.finite hr hp hc) hj
  intro hc s t c d hs ht hv
  refine positive_of_neg_zero hv (positive_powers hb hr hq ha h.thin) hs ?_
  by_contra hd
  obtain ⟨hf,hz⟩ := group_rigid hb hr hq ha h.thin hs ht hv
  obtain ⟨N,hN⟩ := Layers.periodic_step ha hr hp hs ht hd hf hz
  exact h.changes ha hc (N:=N) fun i hi t' ht' => Layers.no_drift hr B hN hi ht'

theorem powers_classes (hr : 0 < r) : Classes (powers r) r := by
  refine ⟨⟨1,by decide,decide_eq_true ⟨1,(one_pow r).symm⟩⟩,?_⟩
  intro k n hk _
  simp only [powers,decide_eq_decide]
  constructor
  · rintro ⟨l,hl⟩
    have hd : k^r ∣ l^r := hl ▸ dvd_mul_right _ _
    obtain ⟨m,rfl⟩ := (Nat.pow_dvd_pow_iff hr.ne').mp hd
    rw [mul_pow] at hl
    exact ⟨m,Nat.eq_of_mul_eq_mul_left (pow_pos hk _) hl⟩
  rintro ⟨l,rfl⟩
  exact ⟨k*l,(mul_pow ..).symm⟩

theorem powers_mask (hr : 0 < r) : Layers.mask (powers r) r = C (Layers.O (powers r)) := by
  ext1;ext1 i
  by_cases hi : i = 0
  · rw [hi,Layers.mask_zero hr,coeff_C_zero]
  rw [coeff_C_of_ne_zero hi,Layers.mask_coeff]
  split
  next hl =>
    ext n
    by_cases hn : Odd n
    · have he : powers r (2^i*n) = false := by
        simp only [powers,decide_eq_false_iff_not]
        rintro ⟨k,hk⟩
        have hd : 2 ∣ k := Nat.prime_two.dvd_of_dvd_pow
          (hk ▸ (dvd_pow_self 2 hi).trans (dvd_mul_right ..))
        have hd' : 2^r ∣ 2^i*n := hk.symm ▸ pow_dvd_pow_of_dvd hd _
        have hh : 2^(i+1) ∣ 2^i*n := (pow_dvd_pow 2 hl).trans hd'
        rw [pow_succ] at hh
        exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr
          (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^i) hh))
      simp [Layers.at_odd hn,digit,he]
    simp [Layers.at_even hn]
  rfl

end PowerClasses
