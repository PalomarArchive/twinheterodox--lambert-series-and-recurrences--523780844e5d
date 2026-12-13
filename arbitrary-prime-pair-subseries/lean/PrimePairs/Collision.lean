module

public import PrimePairs.Expansion

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset

variable {b L K m n : ℕ} {E : Set ℕ}

def late (b L K : ℕ) (E : Set ℕ) (n : ℕ) : ℝ :=
  (L:ℝ) * ∑' i : ℕ, term b E n (i+K)

theorem splitTail (hb : 2 ≤ b) (L K : ℕ) (E : Set ℕ) (n : ℕ) :
    L * tail b E n = (∑ i ∈ range K, L * term b E n i) + late b L K E n := by
  rw [late,← Finset.mul_sum,← mul_add,(summable_tail b E hb n).sum_add_tsum_nat_add]
  rfl

theorem termDiff (hb : 2 ≤ b) (L : ℕ) {i : ℕ} (hi : i < K)
    (he : count E (m+(i+1)) ≡ count E (n+(i+1)) [MOD b^K]) :
    ∃ y : ℤ, L * term b E n i - L * term b E m i = (y:ℝ) := by
  have h := Nat.ModEq.of_dvd (pow_dvd_pow b (show i+1 ≤ K from hi)) he
  obtain ⟨w,hw⟩ := Nat.modEq_iff_dvd.mp h
  refine ⟨(L:ℤ)*w,?_⟩
  have hreal := congrArg (fun v : ℤ => (v:ℝ)) hw
  push_cast at hreal ⊢
  unfold term
  rw [← mul_sub,← sub_mul,hreal,inv_pow]
  field_simp

theorem lateDiff (hb : 2 ≤ b) (h : ∃ w : ℤ, (L:ℝ)*lambert b E = w)
    (he : ∀ i < K, count E (m+(i+1)) ≡ count E (n+(i+1)) [MOD b^K]) :
    ∃ z : ℤ, late b L K E n - late b L K E m = (z:ℝ) := by
  obtain ⟨x,hx⟩ := integerTails b E hb L h m
  obtain ⟨y,hy⟩ := integerTails b E hb L h n
  rw [splitTail hb L K E] at hx hy
  choose! u hu using fun i hi => termDiff hb L hi (he i hi)
  have hs := sum_congr (s₁:=range K) rfl (fun i hi => hu i (mem_range.mp hi))
  rw [sum_sub_distrib,← Int.cast_sum] at hs
  refine ⟨y-x-∑ i ∈ range K, u i,?_⟩
  rw [Int.cast_sub,Int.cast_sub]
  linarith

/-- Recording the low residues determines the signal bit if the series is rational. -/
theorem sameBit (hb : 2 ≤ b) (h : ∃ w : ℤ, (L:ℝ)*lambert b E = w)
    (he : ∀ i < K, count E (m+(i+1)) ≡ count E (n+(i+1)) [MOD b^K])
    {x y : Bool} (hx : |late b L K E m - (if x then 1/2 else 0)| < 1/4)
    (hy : |late b L K E n - (if y then 1/2 else 0)| < 1/4) : x = y := by
  obtain ⟨z,hz⟩ := lateDiff hb h he
  rw [abs_lt] at hx hy
  cases x <;> cases y <;> try rfl
  · simp only [Bool.false_eq_true,↓reduceIte] at hx hy
    have h0 : (0:ℝ) < z := by linarith
    have h1 : (z:ℝ) < 1 := by linarith
    have : 0 < z := by exact_mod_cast h0
    have : z < 1 := by exact_mod_cast h1
    omega
  · simp only [Bool.false_eq_true,↓reduceIte] at hx hy
    have h0 : (z:ℝ) < 0 := by linarith
    have h1 : (-1:ℝ) < z := by linarith
    have : z < 0 := by exact_mod_cast h0
    have : -1 < z := by exact_mod_cast h1
    omega

/-- If the early residues can be read from fewer records than there are
signal vectors, rationality contradicts simultaneous realization. -/
theorem collision {ι σ : Type} [Fintype ι] [Fintype σ]
    (hb : 2 ≤ b) (h : ∃ w : ℤ, (L:ℝ)*lambert b E = w)
    (small : (b^K)^Fintype.card σ < 2^Fintype.card ι)
    (starts : (ι → Bool) → ι → ℕ) (record : (ι → Bool) → σ → Fin (b^K))
    (readback : ∀ x y, record x = record y → ∀ i k, k < K →
      count E (starts x i+(k+1)) ≡ count E (starts y i+(k+1)) [MOD b^K])
    (signal : ∀ x i, |late b L K E (starts x i) - (if x i then 1/2 else 0)| < 1/4) :
    False := by
  classical
  have inj : Function.Injective record := by
    intro x y he
    funext i
    exact sameBit hb h (readback x y he i) (signal x i) (signal y i)
  have hc := Fintype.card_le_of_injective record inj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hc
  exact small.not_ge hc

end PrimePairs
