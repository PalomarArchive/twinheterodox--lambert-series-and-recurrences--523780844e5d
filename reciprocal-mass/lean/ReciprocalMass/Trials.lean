module

public import ReciprocalMass.Window

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve.Window
open Finset Real Scale
open scoped Classical

variable (A : Window) {a n j v N : ℕ} {s B : ℝ}

def pass (a n : ℕ) := n ≡ a [MOD A.W] ∧ Avoid (A.event A.z) n

def count (a : ℕ) (f : Weight) :=
  ∑ n ∈ range A.R, mark (A.pass a n) * f n

def hits (a j v : ℕ) := A.count a fun n => mark (v ∣ n+j)

theorem accuracy {E : Rules} {S : Finset ℕ} (a : ℕ)
    (h₀ : 0 ≤ s) (hs : s ≤ A.t/4) (hn : 0 < N)
    (hr : Room A.t ⌊radius (A.z-s)⌋₊ A.R N)
    (hu : S ⊆ band A.D ⌊radius (A.z-s)⌋₊)
    (hc : ∀ p ∈ S, N.Coprime p) (hf : Fits A.J ⌊radius (A.z-s)⌋₊ E S) :
    |test A.R N a (avoid E) - (A.R:ℝ)/N * V A.L E| ≤ (A.R:ℝ)/N * exp (-A.t) := by
  have hz := A.zhigh hs
  have h := (Nat.floor_le (show 0 ≤ radius (A.z-s) from
    zero_le_one.trans (radius_gt _).le)).trans
    (radius_mono ((sub_le_self _ h₀).trans A.zle))
  exact discrepancy a ((band_safe A.safe _).sub hu).1 A.large A.short h
    (A.medium_size.trans (Nat.le_floor hz)) (A.complete h) hr hn hc hf

theorem negligible : 2 * exp (-A.t) ≤ A.level A.z := by
  refine le_trans ?_ (A.level_floor A.z)
  refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by
    linarith [add_one_le_exp 1]) (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]
  linarith [A.large]

theorem survivors (a : ℕ) : A.base/2 ≤ A.count a 1 := by
  have h₀ : (0:ℝ) ≤ A.t/4 := by linarith [A.large]
  have hz := A.zhigh h₀
  have hr := A.room_start
  rw [← sub_zero A.z] at hr
  have he := A.accuracy a le_rfl h₀ A.pos hr (Subset.refl _) (fun p hp =>
    A.prime p (mem_band.mp hp).1 (mem_band.mp hp).2.1) (A.event_fits hz)
  rw [sub_zero] at he
  have ht : A.count a 1 = test A.R A.W a (avoid (A.event A.z)) := by
    simp only [count,pass,Pi.one_apply,mul_one,test,avoid,mark_pair]
  rw [ht,base]
  have hl := mul_le_mul_of_nonneg_left A.negligible (show 0 ≤ (A.R:ℝ)/A.W by positivity)
  unfold Model.level at *
  linarith only [hl,(abs_le.mp he).1]

theorem direct (a : ℕ) (hj : 0 < j) (hj' : (j:ℝ) ≤ A.M/2) (hv : 0 < v) :
    A.hits a j v ≤ A.base * exp (A.t/20) * unitMass v := by
  have h := divisible_count (I := range A.R) (f := fun n => n+j) (R := ⌊A.M⌋₊) hv
    (fun n hn => by
      have h₁ : (n:ℝ) < A.R := by exact_mod_cast mem_range.mp hn
      exact ⟨by omega,Nat.le_floor (by push_cast; linarith [A.Rupper])⟩)
    (fun _ _ _ _ he => Nat.add_right_cancel he)
  have he : A.M ≤ A.base * exp (A.t/20) := by
    have hb := A.base_large
    rw [neg_div,exp_neg,← div_eq_mul_inv] at hb
    exact (div_le_iff₀ (exp_pos _)).mp hb
  rw [unitMass,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (h.trans ((Nat.floor_le (by linarith [A.Mlarge])).trans he))
  unfold hits count
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) (by positivity)
  rw [mark_pair]
  exact mark_le And.right

def gain (v : ℕ) (B : ℝ) := 1 ≤ B ∧ ∀ Y,
  exp (bill A.J (band A.D Y ∩ v.primeFactors)) ≤ B

theorem reduced (b : ℕ) (h₀ : 0 ≤ s) (hs : s ≤ A.t/4) (hv : 0 < v)
    (hn : 0 < N) (hr : Room A.t ⌊radius (A.z-s)⌋₊ A.R N)
    (hc : N ∣ A.W * v) (hb : A.gain v B) :
    test A.R N b (avoid (skip (A.event (A.z-s)) (band A.D ⌊radius (A.z-s)⌋₊) v)) ≤
      (A.R:ℝ)/N * (2 * (B * exp (s/4)) * A.level A.z) := by
  let Y := ⌊radius (A.z-s)⌋₊
  let S := band A.D Y
  have hp (p) (h : p ∈ S \ v.primeFactors) : N.Coprime p := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    obtain ⟨hp',hd,_⟩ := mem_band.mp h₁
    exact Nat.Coprime.of_dvd_left hc
      (Nat.coprime_mul_iff_left.mpr ⟨A.prime _ hp' hd,skip_coprime hv hp' h₂⟩)
  have hf := A.event_fits (A.zhigh hs)
  have he := (abs_le.mp (A.accuracy b h₀ hs hn hr sdiff_subset hp
    (hf.keep (S \ v.primeFactors)))).2
  have hL := A.complete ((Nat.floor_le (zero_le_one.trans (radius_gt _).le)).trans
    (radius_mono ((sub_le_self _ h₀).trans A.zle)))
  have hh := skip_le hf hL (band_safe A.safe _) v
  have h₂ : A.level (A.z-s) ≤ exp (s/4)*A.level A.z := by
    have h := A.ratio (z := A.z) (sub_le_self _ h₀) A.zones
    rwa [show 4*(1/16:ℝ)*(A.z-(A.z-s)) = s/4 by ring] at h
  have h₃ := hh.trans (mul_le_mul (hb.2 _) h₂ (V_nn ..) (zero_le_one.trans hb.1))
  have h₄ : exp (-A.t) ≤ B * exp (s/4) * A.level A.z := by
    refine le_trans (show exp (-A.t) ≤ A.level A.z by linarith [A.negligible,exp_pos (-A.t)]) ?_
    exact le_mul_of_one_le_left (V_nn ..) (one_le_mul_of_one_le_of_one_le hb.1
      (one_le_exp (by positivity)))
  apply le_trans (sub_le_iff_le_add.mp he)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold skip at h₃
  unfold Model.level at *
  linarith only [h₃,h₄]

end ReciprocalMass.Sieve.Window
