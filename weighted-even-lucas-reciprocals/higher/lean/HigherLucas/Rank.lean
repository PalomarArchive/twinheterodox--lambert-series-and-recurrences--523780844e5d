module

public import HigherLucas.Crossing

@[expose] public section
noncomputable section
namespace HigherLucas
open Real Filter Finset

/-- Lower and upper envelopes for a sequence of small integer linear
forms. Separate existence at every large index suffices. -/
def Forms {ι : Type*} [Fintype ι] (θ : ι → ℝ) (A B : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ L : ι → ℤ,
    (∀ i, |(L i : ℝ)| ≤ exp ((B+ε)*n^2)) ∧
    exp ((-A-ε)*n^2) ≤ |∑ i, (L i : ℝ)*θ i| ∧
    |∑ i, (L i : ℝ)*θ i| ≤ exp ((-A+ε)*n^2)

theorem margin {v X C Q L : ℝ} {m n m₀ : ℕ} {A B ε : ℝ}
    (hv : 0 < v) (hc : 0 ≤ C) (hb : 0 < B) (he : 0 < ε)
    (hQ : exp ((B+5*ε)*n^2) ≤ Q) (hX : X = v * L) (hL : exp ((-A-ε)*m^2) ≤ L)
    (hu : L ≤ exp ((-A+ε)*m^2)) (hm : m ≤ n)
    (ht : log (2*v) ≤ (A-ε)*m^2)
    (hs : (A+ε)*m^2 ≤ log (2*v) + 3*ε*n^2 + (A+ε)*m₀^2)
    (hn : log (2*C+1) + (A+ε)*m₀^2 ≤ ε*n^2) :
    X ≤ 1/2 ∧ exp ((B+ε)*m^2)*C/Q < X := by
  have hq : 0 < Q := (exp_pos _).trans_le hQ
  have hv' : 0 < 2*v := by positivity
  rw [hX]
  constructor
  · have h := exp_le_exp.mpr (show log (2*v) + (-A+ε)*m^2 ≤ 0 by linarith)
    rw [exp_add,exp_log hv',exp_zero] at h
    linarith [mul_le_mul_of_nonneg_left hu hv.le]
  rw [div_lt_iff₀ hq]
  have h := exp_le_exp.mpr
    (show (B+ε)*m^2 + log (2*C+1) ≤ log (2*v) + (-A-ε)*m^2 + (B+5*ε)*n^2 by
      have hh : (B+ε)*(m:ℝ)^2 ≤ (B+ε)*(n:ℝ)^2 := by gcongr
      linarith)
  rw [exp_add,exp_add,exp_add,exp_log hv', exp_log (by positivity : 0 < 2*C+1)] at h
  have hlo := (exp_pos _).trans_le hL
  have ht' := mul_le_mul (mul_le_mul_of_nonneg_left hL hv'.le) hQ
    (exp_pos _).le (by positivity)
  linarith [exp_pos ((B+ε)*m^2)]

theorem nesterenko {ι : Type*} [Fintype ι] (θ : ι → ℝ) (zero : ι)
    (hzero : θ zero = 1) (A B : ℝ) (_ha : 0 < A) (hb : 0 < B) (h : Forms θ A B) :
    1 + A/B ≤ (Module.finrank ℚ (valueSpan θ) : ℝ) := by
  obtain ⟨d,hd,⟨coords⟩⟩ := exists_integerCoordinates θ zero hzero
  rw [← hd,Nat.cast_add,Nat.cast_one,add_comm (d:ℝ),add_le_add_iff_left,div_le_iff₀ hb]
  by_contra! hbad
  let ε := (A-d*B)/(2*(1+5*d))
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  have hdiff : 0 < A-ε-d*(B+5*ε) := by
    have heq : ε * (2*(1+5*d)) = A-d*B := div_mul_cancel₀ _ (by positivity)
    linarith
  have hea : ε < A := by linarith [show (0:ℝ) ≤ d*(B+5*ε) by positivity]
  obtain ⟨m',hforms⟩ := eventually_atTop.1 (h ε he)
  obtain ⟨v,hv⟩ := exists_nat_gt (2*A/ε)
  let m₀ := max (max v 1) m'
  have hm₀ : 1 ≤ m₀ := by unfold m₀; omega
  have hme : 2*A ≤ ε*m₀ := (div_le_iff₀' he).mp
    (hv.le.trans (by exact_mod_cast (show v ≤ m₀ by unfold m₀; omega)))
  let C := coordSize coords
  let D : ℝ := coords.denominator
  have hC : 0 ≤ C := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ abs_nonneg _
  have hD : 1 ≤ D := by unfold D; exact_mod_cast (show 1 ≤ coords.denominator from coords.pos)
  obtain ⟨n,hn,hbig,herr⟩ := ((eventually_ge_atTop m₀).and
    ((large_square (C := log (2*D) + d*log 2) hdiff).and
      (large_square (C := log (2*C+1) + (A+ε)*m₀^2) he))).exists
  obtain ⟨Q,hq,hQ,hu⟩ := approx_scale (d := d) hD hb he hbig
  obtain ⟨q,hq',hmax,hnear⟩ := near_integer coords hq
  rw [Fintype.card_fin] at hmax
  have hv : 1 ≤ (q:ℝ)*D := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq') hD
  have ht : 0 ≤ log (2*(q*D)) := log_nonneg (by linarith)
  obtain ⟨m,hm,hmn,hupper,hlower⟩ := crossing he hea hme hm₀ hn ht
    (by rw [← mul_assoc]; exact hu q hq' hmax)
  obtain ⟨L,hL,hl,hl'⟩ := hforms m (by unfold m₀ at hm; omega)
  obtain ⟨W,hw⟩ := hnear _ L hL
  have hx : |(q:ℝ)*D*(∑ i, (L i:ℝ)*θ i)| = q*D*|∑ i, (L i:ℝ)*θ i| := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < (q:ℝ)*D)]
  have hh := margin (by linarith : 0 < (q:ℝ)*D) hC hb he hQ hx hl hl' hmn hupper hlower herr
  exact force_zero hh.1 (hw.trans_lt hh.2)

end HigherLucas
