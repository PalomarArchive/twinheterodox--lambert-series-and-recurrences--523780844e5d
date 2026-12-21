module

public import FormPrimes.Power.Cancellation

@[expose] public section
noncomputable section
namespace PowerClasses.Sieve
open Finset Real
open scoped Classical

def zeroes : Rules := fun _ => {0}

variable {S D : Finset ℕ} {W R : ℕ}

theorem zero_fit (hs : ∀ p ∈ S, Nat.Prime p) : Fit zeroes S := by
  intro p hp
  have h := hs p hp
  exact ⟨h,singleton_subset_iff.mpr (mem_range.mpr h.pos),by simpa [zeroes] using h.two_le⟩

theorem Closed.vol_mul (h : Closed D) (hs : ∀ p ∈ S, Nat.Prime p)
    (hf : ∀ d ∈ D, d.primeFactors ⊆ S) : vol zeroes S * harmonic D ≤ 1 := by
  induction S using Finset.induction_on generalizing D with
  | empty => simpa [vol,harmonic] using h.harmonic_le hs hf
  | @insert p S hp ih =>
    let E := D.filter fun d => ¬p ∣ d
    have he : Closed E := by
      refine ⟨fun _ hd => h.pos _ (mem_filter.mp hd).1,?_⟩
      intro d hd c hc
      obtain ⟨h1,h2⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨h.div _ h1 _ hc,fun x => h2 (dvd_trans x hc)⟩
    have ht : ∀ q ∈ S, Nat.Prime q := fun q hq => hs _ (mem_insert_of_mem hq)
    have hh := ih he ht (by
      intro d hd r hr
      obtain ⟨h1,h2⟩ := mem_filter.mp hd
      exact (mem_insert.mp (hf d h1 hr)).resolve_left
        (fun x => h2 (x ▸ (Nat.mem_primeFactors.mp hr).2.1)))
    have ha : harmonic (D.filter fun d => p ∣ d) + harmonic E = harmonic D :=
      sum_filter_add_sum_filter_not _ _ _
    have hu : vol zeroes (insert p S) = (1-1/(p:ℝ))*vol zeroes S := by
      rw [vol,prod_insert hp]; simp [vol,zeroes,rate]
    rw [hu,mul_comm _ (vol zeroes _),mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_fit ht).vol_pos.le) hh
    linarith [h.multiples p]

def smallPrimes (W : ℕ) := (range (W+1)).filter Nat.Prime

theorem in_small (W : ℕ) : ∀ p ∈ smallPrimes W, Nat.Prime p :=
  fun _ h => (mem_filter.mp h).2

theorem vol_log (hW : 0 < W) : vol zeroes (smallPrimes W) * log W ≤ 1 := by
  have hd : Closed (Ico 1 W) := by
    refine ⟨fun _ h => (mem_Ico.mp h).1,?_⟩
    intro d hd c hc
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hd
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos hc h₁,(Nat.le_of_dvd h₁ hc).trans_lt h₂⟩
  have ht := hd.vol_mul (in_small W) (by
    intro d h p hp
    obtain ⟨hh,hp',_⟩ := Nat.mem_primeFactors.mp hp
    have hv := Nat.le_of_dvd (hd.pos d h) hp'
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Ico.mp h).2; omega),hh⟩)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_fit (in_small W)).vol_pos.le) ht
  simpa [harmonic] using (sum_inv (a:=1) (b:=W) (by decide) hW).1

structure Majorant (R W : ℕ) (U V : ℝ) where
  w : Weight
  nn : ∀ n, 0 ≤ w n
  high : ∀ p : ℕ, p.Prime → W < p → 1 ≤ w p
  total : ∑ n ∈ range R, w n ≤ U
  cancel : ∀ ⦃g : ℕ → ℂ⦄ ⦃C : ℝ⦄, 0 ≤ C → Quiet R g C →
    Quiet R (fun n => w n * g n) (V*C)

theorem majorant (R : ℕ) (hW : 0 < W) (ht : 1 ≤ log W) :
    Nonempty (Majorant R W (2*R/log W+exp (4096*log W)) (exp (4096*log W))) := by
  have hs := in_small W
  have hv (p) (hp : p ∈ smallPrimes W) : log p ≤ log W :=
    log_le_log (by exact_mod_cast (hs p hp).pos)
      (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1))
  have hl : Legal zeroes (smallPrimes W) 1 (log W) :=
    ⟨zero_fit hs,hv,fun p hp => by simpa [zeroes] using hv p hp⟩
  obtain ⟨_,⟨D⟩⟩ := stratified hl ht
  refine ⟨⟨D.u,fun n => (mark_nn _).trans (D.high n),?_,?_,?_⟩⟩
  · intro p hp h
    apply le_trans _ (D.high p)
    have hh : ∀ q ∈ smallPrimes W, p%q ∉ zeroes q := by
      intro q hq hx
      have hd := Nat.dvd_of_mod_eq_zero (mem_singleton.mp hx)
      have he := (Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hd
      have hi := mem_range.mp (mem_filter.mp hq).1
      omega
    exact le_of_eq (mark_yes hh).symm
  · have hx := (abs_le.mp (D.upper.dist R 1 0 (by decide) (by simp))).2
    have hy := (abs_le.mp D.above).2
    have hz := (zero_fit hs).vol_pos
    have ht' : 0 < log W := by linarith
    have hu : D.x ≤ 2/log W := by
      apply le_trans (b:=2*vol zeroes (smallPrimes W)) (by linarith)
      rw [le_div_iff₀ ht']
      linarith [vol_log hW]
    simp [test,mark,Nat.modEq_zero_iff_dvd] at hx
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) R),
      show (R:ℝ)*(2/log W)=2*R/log W by ring]
  · intro g C hc h
    exact D.upper.quiet (fun _ _ => rfl) hc h

end PowerClasses.Sieve
