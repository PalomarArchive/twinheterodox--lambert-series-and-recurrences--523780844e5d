module

public import FormPrimes.Power.Sparse

@[expose] public section
noncomputable section
namespace PowerClasses
open Filter Finset Real
open scoped Classical

def Stable (a : ℕ → ℤ) (r : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n : ℕ, 0 < n → a (p^r*n) = a n

variable {a g : ℕ → ℤ} {b r : ℕ}

theorem Stable.near (hs : Stable g r) (hd : Sparse fun n => a n ≠ g n)
    {C δ : ℝ} (hc : 0 < C) (he : 0 < δ) :
    ∀ᶠ Z : ℝ in atTop, ∀ p ∈ window Z, ((changes a r p (Z^C)).card:ℝ) ≤ Z^δ := by
  let D := 2*(r:ℝ)+C
  have hh : 0 < δ/2 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  filter_upwards [hd.atPower hc hh,hd.atPower (show 0 < D by unfold D;positivity) hh,
    eventually_ge_atTop (N:ℝ),eventually_ge_atTop 2,
    (tendsto_rpow_atTop hh).eventually (eventually_ge_atTop 2)] with Z h1 h2 hn hz ht
  intro p hp
  obtain ⟨hpr,hl,hu⟩ := inWindow hp
  have hp' := hN p (Nat.cast_le.mp (hn.trans hl)) hpr
  let s := changes a r p (Z^C)
  let t := s.filter fun n => a (p^r*n) ≠ g (p^r*n)
  have sub : s ⊆ hits (fun n => a n ≠ g n) (Z^C) ∪ t := by
    intro n h
    obtain ⟨hh',h'⟩ := mem_filter.mp h
    by_cases hd' : a n = g n
    · exact mem_union_right _ (mem_filter.mpr ⟨h,fun h0 =>
        h' (h0.trans ((hp' n (mem_Icc.mp hh').1).trans hd'.symm))⟩)
    obtain ⟨hh1,hh2⟩ := mem_Icc.mp hh'
    exact mem_union_left _ (mem_hits.mpr ⟨hh1,(Nat.le_floor_iff' (Nat.ne_of_gt hh1)).mp hh2,hd'⟩)
  have hi : t.card ≤ (hits (fun n => a n ≠ g n) (Z^D)).card := by
    refine card_le_card_of_injOn (fun n => p^r*n) ?_
      (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (pow_pos hpr.pos r) e)
    intro n h
    obtain ⟨h',he'⟩ := mem_filter.mp h
    obtain ⟨hn',hm⟩ := mem_Icc.mp (mem_filter.mp h').1
    have hh' : 0 < Z := by linarith
    refine mem_hits.mpr ⟨Nat.mul_pos (pow_pos hpr.pos _) hn',?_,he'⟩
    rw [Nat.cast_mul,Nat.cast_pow,show D = 2*(r:ℝ)+C from rfl,Real.rpow_add hh',
      Real.rpow_mul_natCast hh'.le,Real.rpow_two]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hu.trans (by nlinarith)) _)
      ((Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))) (by positivity) (by positivity)
  refine (Nat.cast_le.mpr ((card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left hi _)))).trans ?_
  rw [Nat.cast_add]
  have : 0 < Z := by linarith
  have he' : Z^(δ/2)*Z^(δ/2) = Z^δ := by rw [← Real.rpow_add this,add_halves]
  nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ Z^(δ/2))]

theorem finite_support (hs : Stable g r) (hd : Sparse fun n => a n ≠ g n)
    (hq : searchFor b r) (ha : Bounded a) (hv : RationalValue b a) :
    {n | a n ≠ 0}.Finite := by
  by_contra hi
  obtain ⟨C,δ,hc,he,h⟩ := hq a ha hi hv (log 2/8) (by
    have := log_pos (by norm_num : (1:ℝ) < 2);positivity)
  obtain ⟨Z,hz,h1,h2⟩ := (many_primes.and_eventually (h.and (hs.near hd hc he))).exists
  have hh : window Z ⊆ few a r Z (Z^C) (Z^δ) := fun p hp => mem_filter.mpr ⟨hp,h2 p hp⟩
  exact (not_lt_of_ge (hz.trans (Nat.cast_le.mpr (card_le_card hh)))) h1

theorem Stable.vanish (hr : 0 < r) (hs : Stable g r) (hd : Sparse fun n => g n ≠ 0)
    (n : ℕ) (hn : 0 < n) : g n = 0 := by
  by_contra h
  let D := 2*(r:ℝ)+1
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  have hl := log_wins (show 0 < log 2/8 by have := log_pos (by norm_num : (1:ℝ)<2);positivity)
    (show (0:ℝ) < 1/2 by norm_num) 1
  obtain ⟨Z,hz,h1,h2,h3,h4,h5⟩ := (many_primes.and_eventually
    ((hd.atPower (show 0 < D by unfold D;positivity) (show (0:ℝ) < 1/2 by norm_num)).and
    (hl.and ((eventually_ge_atTop 2).and ((eventually_ge_atTop (N:ℝ)).and
      (eventually_ge_atTop (n:ℝ))))))).exists
  have hp : 0 < Z := by linarith
  have h6 : (window Z).card ≤ (hits (fun n => g n ≠ 0) (Z^D)).card := by
    refine card_le_card_of_injOn (fun p => p^r*n) ?_ (fun _ _ _ _ e =>
      Nat.pow_left_injective hr.ne' (Nat.eq_of_mul_eq_mul_right hn e))
    intro p h'
    obtain ⟨hpr,hl',hu⟩ := inWindow h'
    refine mem_hits.mpr ⟨Nat.mul_pos (pow_pos hpr.pos _) hn,?_,?_⟩
    · rw [Nat.cast_mul,Nat.cast_pow,show D = 2*(r:ℝ)+1 from rfl,Real.rpow_add hp,
        Real.rpow_mul_natCast hp.le,Real.rpow_two,Real.rpow_one]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hu.trans (by nlinarith)) _)
        h5 (by positivity) (by positivity)
    rwa [hN p (Nat.cast_le.mp (h4.trans hl')) hpr n hn]
  have hc := (div_le_iff₀ (log_pos (show 1 < Z by linarith))).mp
    (hz.trans ((Nat.cast_le.mpr h6).trans h1))
  have he : Z^((1:ℝ)/2)*Z^((1:ℝ)/2)=Z := by
    rw [← Real.rpow_add hp,add_halves,Real.rpow_one]
  nlinarith [mul_lt_mul_of_pos_left h2 (show 0 < Z^((1:ℝ)/2) by positivity),
    congrArg (log 2/8 * ·) he]

theorem rigidity (hr : 0 < r) (hs : Stable g r) (hd : Sparse fun n => a n ≠ g n)
    (hq : searchFor b r) (ha : Bounded a) (hv : RationalValue b a) :
    {n | a n ≠ 0}.Finite ∧ ∀ n, 0 < n → g n = 0 := by
  have hf := finite_support hs hd hq ha hv
  have ht : Sparse fun n => a n ≠ 0 := by
    intro α hα
    filter_upwards [(tendsto_rpow_atTop hα).eventually
      (eventually_ge_atTop (hf.toFinset.card:ℝ))] with X hx
    exact (Nat.cast_le.mpr (card_le_card fun n hn =>
      hf.mem_toFinset.mpr (mem_hits.mp hn).2.2)).trans hx
  exact ⟨hf,hs.vanish hr ((ht.add hd).sub (fun n _ h => or_iff_not_imp_left.mpr (fun hz he => h (he.symm.trans (not_not.mp hz)))))⟩

end PowerClasses
