module

public import PowerClasses.Recurrence

@[expose] public section
noncomputable section
namespace PowerClasses
open Filter Finset Real
open scoped Classical

def Restricted (A B : ℕ → Bool) (S : Finset ℕ) : Prop :=
  ∀ t : ℕ, Odd t → t ∉ S → ∀ i : ℕ, B (2^i*t) = A (2^i*t)

def Changing (B : ℕ → Bool) (r : ℕ) := {n : ℕ | B (2^r*n) ≠ B n}.Infinite

variable {A B : ℕ → Bool} {S : Finset ℕ} {r : ℕ}

theorem thin_ray (t : ℕ) : Sparse (fun n => ∃ i : ℕ, n = 2^i*t) := by
  intro α ha
  have hl : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [log_wins (half_pos hl) ha 1,(tendsto_rpow_atTop ha).eventually
    (eventually_ge_atTop 2),eventually_ge_atTop 1] with X hx ht hX
  let m := ⌊log X / log 2⌋₊
  have he : hits (fun n => ∃ i : ℕ, n = 2^i*t) X ⊆ (range (m+1)).image (fun i => 2^i*t) := by
    intro n hn
    obtain ⟨hp,hu,i,rfl⟩ := mem_hits.mp hn
    have ht' : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
    have h' : (2:ℝ)^i ≤ X :=
      (show (2:ℝ)^i ≤ (↑(2^i*t:ℕ):ℝ) by exact_mod_cast Nat.le_mul_of_pos_right _ ht').trans hu
    refine mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor ?_)),rfl⟩
    rw [le_div_iff₀ hl,← log_pow]
    exact log_le_log (by positivity) h'
  have hh : (m:ℝ) ≤ log X/log 2 := Nat.floor_le (div_nonneg (log_nonneg hX) hl.le)
  refine (Nat.cast_le.mpr ((card_le_card he).trans card_image_le)).trans ?_
  rw [card_range,Nat.cast_add,Nat.cast_one]
  linarith [(show (m:ℝ) ≤ X^α/2 from hh.trans ((div_le_iff₀ hl).mpr (by linarith)))]

theorem Restricted.thin (h : Restricted A B S) : Sparse fun n => B n ≠ A n := by
  refine (Sparse.union (s:=S) (T:=fun t n => ∃ i : ℕ, n = 2^i*t) (fun t _ => thin_ray t)).sub ?_
  intro n hn hh
  obtain ⟨i,t,ht,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  exact ⟨t,by by_contra h'; exact hh (h t ht h' i),i,rfl⟩

theorem Restricted.changes (h : Restricted A B S) (ha : Classes A r) (hc : Changing B r)
    {N : ℕ} (he : ∀ i, N ≤ i → ∀ t : ℕ, Odd t → B (2^r*(2^i*t)) = B (2^i*t)) : False := by
  apply hc
  refine ((finite_toSet (range N ×ˢ S)).image (fun p => 2^p.1*p.2)).subset ?_
  intro n hn
  have hp : n ≠ 0 := fun e => hn (by simp [e])
  obtain ⟨i,t,ht,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hp
  refine ⟨(i,t),mem_product.mpr ⟨mem_range.mpr (lt_of_not_ge (fun hi => hn (he i hi t ht))),?_⟩,rfl⟩
  by_contra hh
  apply hn
  rw [← mul_assoc,← pow_add,h t ht hh,h t ht hh,pow_add,mul_assoc,ha.2 2 _ (by decide) (by omega)]

def remainder (B : ℕ → Bool) (r : ℕ) (n : ℕ) :=
  Layers.difference r (digit B) n - odds B n

theorem Restricted.finite (hr : 0 < r) (h : Restricted A B S) (ha : Layers.mask A r = Polynomial.C (Layers.O A))
    (hc : ¬Changing B r) : {n | remainder B r n ≠ 0}.Finite := by
  have hf : {n | B (2^r*n) ≠ B n}.Finite := not_not.mp hc
  refine ((hf.image (fun n => 2^r*n)).union
    ((finite_toSet (range r ×ˢ S)).image (fun p => 2^p.1*p.2))).subset ?_
  intro n hn
  have hp : n ≠ 0 := fun e => hn (by simp [remainder,Layers.difference,digit,odds,dil,e])
  by_cases hd : 2^r ∣ n
  · obtain ⟨m,rfl⟩ := hd
    left
    refine ⟨m,?_,rfl⟩
    change B (2^r*m) ≠ B m
    intro he
    have hm : m ≠ 0 := by rintro rfl;simp at hp
    have ho : ¬Odd (2^r*m) := Nat.not_odd_iff_even.mpr
      (even_iff_two_dvd.mpr ((dvd_pow_self 2 hr.ne').trans (dvd_mul_right ..)))
    exact hn (by simp [remainder,Layers.difference,dil,odds,ho,digit,he,hm])
  obtain ⟨i,t,ht,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hp
  have hi : i < r := lt_of_not_ge (fun h' => hd ((pow_dvd_pow 2 h').trans (dvd_mul_right ..)))
  right
  refine ⟨(i,t),mem_product.mpr ⟨mem_range.mpr hi,?_⟩,rfl⟩
  by_contra ht'
  apply hn
  by_cases h0 : i = 0
  · simp only [remainder,Layers.difference,dil,ite_eq_right hd]
    simp [odds,h0,ht]
  have h1 := Layers.coordinate A r i ht
  rw [ha,Polynomial.coeff_C_of_ne_zero h0] at h1
  have hf' : A (2^i*t) = false := by by_contra! hh;simp [hi,hh] at h1
  simp [remainder,Layers.difference,dil,hd,digit,odds,h t ht ht',hf']

end PowerClasses
