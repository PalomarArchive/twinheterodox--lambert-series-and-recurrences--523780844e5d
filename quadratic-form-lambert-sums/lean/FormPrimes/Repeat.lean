module

public import FormPrimes.Power.Signed
public import FormPrimes.Basic

@[expose] public section
noncomputable section
namespace FormPrimes
open Filter Finset Real PowerClasses
open scoped Classical

/-- Many primes in arbitrarily large dyadic intervals. -/
def Frequent (P : ℕ → Prop) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ Z : ℝ in atTop, ρ * Z / log Z ≤ (((window Z).filter P).card : ℝ)

def Repeats (g : ℕ → ℤ) (r p : ℕ) :=
  ∀ n : ℕ, 0 < n → g (p^r*n) = g n

/- Adapted from PowerClasses.Rigidity. We restrict each count to just the
   primes at which the coefficient sequence is invariant. -/
variable {a g : ℕ → ℤ} {b r : ℕ}

theorem near (hd : Sparse fun n => a n ≠ g n)
    {C δ : ℝ} (hc : 0 < C) (he : 0 < δ) :
    ∀ᶠ Z : ℝ in atTop, ∀ p ∈ window Z, Repeats g r p → ((changes a r p (Z^C)).card:ℝ) ≤ Z^δ := by
  let D := 2*(r:ℝ)+C
  have hh : 0 < δ/2 := by positivity
  filter_upwards [hd.atPower hc hh,hd.atPower (show 0 < D by unfold D;positivity) hh,
    eventually_ge_atTop 2,
    (tendsto_rpow_atTop hh).eventually (eventually_ge_atTop 2)] with Z h1 h2 hz ht
  intro p hp hp'
  obtain ⟨hpr,hl,hu⟩ := inWindow hp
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

theorem finite_support (hs : Frequent (Repeats g r)) (hd : Sparse fun n => a n ≠ g n)
    (hq : searchFor b r) (ha : Bounded a) (hv : RationalValue b a) :
    {n | a n ≠ 0}.Finite := by
  by_contra hi
  obtain ⟨ρ,hρ,hz⟩ := hs
  obtain ⟨C,δ,hc,he,h⟩ := hq a ha hi hv ρ hρ
  obtain ⟨Z,h0,h1,h2⟩ := (hz.and_eventually (h.and (near hd (r:=r) hc he))).exists
  refine (not_lt_of_ge (h0.trans (Nat.cast_le.mpr (card_le_card ?_)))) h1
  intro p hp
  obtain ⟨hh,ht⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hh,h2 p hh ht⟩

theorem vanish (hr : 0 < r) (hs : Frequent (Repeats g r)) (hd : Sparse fun n => g n ≠ 0)
    (n : ℕ) (hn : 0 < n) : g n = 0 := by
  by_contra h
  let D := 2*(r:ℝ)+1
  obtain ⟨ρ,hρ,hz⟩ := hs
  have hl := log_wins hρ
    (show (0:ℝ) < 1/2 by norm_num) 1
  obtain ⟨Z,h0,h1,h2,h3,h5⟩ := (hz.and_eventually
    ((hd.atPower (show 0 < D by unfold D;positivity) (show (0:ℝ) < 1/2 by norm_num)).and
    (hl.and ((eventually_ge_atTop 2).and (eventually_ge_atTop (n:ℝ)))))).exists
  have hp : 0 < Z := by linarith
  have h6 : ((window Z).filter (Repeats g r)).card ≤ (hits (fun n => g n ≠ 0) (Z^D)).card := by
    refine card_le_card_of_injOn (fun p => p^r*n) ?_ (fun _ _ _ _ e =>
      Nat.pow_left_injective hr.ne' (Nat.eq_of_mul_eq_mul_right hn e))
    intro p h'
    obtain ⟨hpr,hl',hu⟩ := inWindow (mem_filter.mp h').1
    refine mem_hits.mpr ⟨Nat.mul_pos (pow_pos hpr.pos _) hn,?_,?_⟩
    · rw [Nat.cast_mul,Nat.cast_pow,show D = 2*(r:ℝ)+1 from rfl,Real.rpow_add hp,
        Real.rpow_mul_natCast hp.le,Real.rpow_two,Real.rpow_one]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hu.trans (by nlinarith)) _)
        h5 (by positivity) (by positivity)
    rwa [(mem_filter.mp h').2 n hn]
  have hc := (div_le_iff₀ (log_pos (show 1 < Z by linarith))).mp
    (h0.trans ((Nat.cast_le.mpr h6).trans h1))
  have he : Z^((1:ℝ)/2)*Z^((1:ℝ)/2)=Z := by
    rw [← Real.rpow_add hp,add_halves,Real.rpow_one]
  nlinarith [mul_lt_mul_of_pos_left h2 (show 0 < Z^((1:ℝ)/2) by positivity),
    congrArg (ρ * ·) he]

theorem rigidity (hr : 0 < r) (hs : Frequent (Repeats g r)) (hd : Sparse fun n => a n ≠ g n)
    (hq : searchFor b r) (ha : Bounded a) (hv : RationalValue b a) :
    {n | a n ≠ 0}.Finite ∧ ∀ n, 0 < n → g n = 0 := by
  have hf := finite_support hs hd hq ha hv
  have ht : Sparse fun n => a n ≠ 0 := by
    intro α hα
    filter_upwards [(tendsto_rpow_atTop hα).eventually
      (eventually_ge_atTop (hf.toFinset.card:ℝ))] with X hx
    exact (Nat.cast_le.mpr (card_le_card fun n hn =>
      hf.mem_toFinset.mpr (mem_hits.mp hn).2.2)).trans hx
  exact ⟨hf,vanish hr hs ((ht.add hd).sub (fun n _ h => or_iff_not_imp_left.mpr (fun hz he => h (he.symm.trans (not_not.mp hz)))))⟩

end FormPrimes
