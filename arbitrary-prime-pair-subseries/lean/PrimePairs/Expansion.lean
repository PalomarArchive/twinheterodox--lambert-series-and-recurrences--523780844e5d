module

public import PrimePairs.Deletion
public import PrimePowersLambert.Independence
public import SparseLambert.Sets

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

def lambert (b : ℕ) (E : Set ℕ) : ℝ :=
  ∑' n : ℕ, if n ∈ E then 1/((b:ℝ)^n-1) else 0

def entry (E : Set ℕ) (r : ℝ) (i m : ℕ) : ℝ :=
  if m ∈ hits E (i+1) then r^(i+1) else 0

def term (b : ℕ) (E : Set ℕ) (n i : ℕ) : ℝ :=
  (count E (n+(i+1)):ℝ)*((b:ℝ)⁻¹)^(i+1)

def tail (b : ℕ) (E : Set ℕ) (n : ℕ) : ℝ := ∑' i, term b E n i

theorem row (E : Set ℕ) (r : ℝ) (i : ℕ) :
    ∑' m, entry E r i m = (count E (i+1):ℝ)*r^(i+1) := by
  let S := hits E (i+1)
  rw [tsum_eq_sum (f:=entry E r i) (s:=S) (fun m h => ite_eq_right h)]
  have he : ∀ m ∈ S, entry E r i m = r^(i+1) := fun _ h => ite_eq_left h
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  rfl

theorem col (E : Set ℕ) (b m : ℕ) (hb : 2 ≤ b) :
    ∑' i, entry E (b:ℝ)⁻¹ i m = if m ∈ E then 1/((b:ℝ)^m-1) else 0 := by
  by_cases hz : m = 0
  · subst m
    simp [entry,hits,Nat.mem_divisors]
  by_cases h : m ∈ E
  · have hm : ∀ i, entry E (b:ℝ)⁻¹ i m = PrimePowersLambert.ray (b:ℝ)⁻¹ m 0 i := by
      intro i
      simp [entry,hits,PrimePowersLambert.ray,h,Nat.mem_divisors]
    rw [ite_eq_left h,tsum_congr hm,PrimePowersLambert.ray_sum b m 0 hb (by omega)]
    simp [SparseLambert.kernel]
  simp [entry,hits,h]

theorem entries (E : Set ℕ) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    Summable (Function.uncurry (entry E r)) := by
  have hp : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry (entry E r) p := by
    rintro ⟨i,m⟩
    simp only [Function.uncurry_apply_pair,entry]
    split <;> positivity
  apply (summable_prod_of_nonneg hp).mpr
  constructor
  · intro i
    exact summable_of_ne_finset_zero (s:=hits E (i+1)) (fun m h => ite_eq_right h)
  have h := hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_eq_abs,abs_of_pos hr] : ‖r‖ < 1)
  apply Summable.of_nonneg_of_le (fun i => tsum_nonneg fun m => hp (i,m)) _
    ((summable_nat_add_iff 1).mpr h.summable)
  intro i
  simp only [Function.uncurry_apply_pair,row]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold count hits
  exact_mod_cast (card_filter_le _ _).trans (Nat.card_divisors_le_self _)

theorem expansion (b : ℕ) (E : Set ℕ) (hb : 2 ≤ b) :
    lambert b E = ∑' i : ℕ, (count E (i+1):ℝ)*((b:ℝ)⁻¹)^(i+1) := by
  obtain ⟨hr,hr',_⟩ := PrimePowersLambert.base b hb
  have h := (entries E _ hr (by linarith)).tsum_comm
  simp_rw [col E b _ hb,row] at h
  exact h

theorem summable_tail (b : ℕ) (E : Set ℕ) (hb : 2 ≤ b) (n : ℕ) : Summable (term b E n) := by
  obtain ⟨hr,hr',_⟩ := PrimePowersLambert.base b hb
  have hs : Summable (term b E 0) := by
    apply (entries E _ hr (by linarith)).prod.congr
    intro i
    simp only [Function.uncurry_apply_pair,term,zero_add,row]
  apply (((summable_nat_add_iff n).mpr hs).mul_right ((b:ℝ)^n)).congr
  intro i
  rw [term,term,zero_add,show i+n+1 = n+(i+1) by omega,pow_add,inv_pow]
  field_simp

theorem integerTails (b : ℕ) (E : Set ℕ) (hb : 2 ≤ b) (L : ℕ)
    (h : ∃ w : ℤ, (L:ℝ)*lambert b E = w) (n : ℕ) : ∃ w : ℤ, (L:ℝ)*tail b E n = w := by
  induction n with
  | zero => simpa only [expansion b E hb,tail,term,zero_add] using h
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    let c := count E (n+1)
    have he : (b:ℝ) * tail b E n = c + tail b E (n+1) := by
      rw [tail,(summable_tail b E hb n).tsum_eq_zero_add,mul_add,← tsum_mul_left,tail]
      congr 1
      · simp only [term,zero_add,pow_one,c];field_simp
      apply tsum_congr
      intro i
      rw [term,term,show n+(i+1+1)=n+1+(i+1) by omega,pow_succ' _ (i+1)]
      field_simp
    refine ⟨(b:ℤ)*w-L*c,?_⟩
    push_cast
    rw [← hw]
    rw [mul_left_comm (b:ℝ) (L:ℝ),he,mul_add]
    ring

theorem sparse (b : ℕ) (E : Set ℕ) (hb : 2 ≤ b) (hi : E.Infinite)
    (hs : Summable (E.indicator (fun j => (1:ℝ)/j))) : Irrational (lambert b E) := by
  rintro ⟨q,hq⟩
  apply hi
  have he : symmDiff E (∅ : Set ℕ) = E := by ext; simp [Set.mem_symmDiff]
  have h := (SparseLambert.difference b E ∅ hb (by rw [he];exact hs)).mp
    ⟨q,by rw [hq];simp [SparseLambert.subseries,lambert,Set.indicator]⟩
  exact he ▸ h

end PrimePairs
