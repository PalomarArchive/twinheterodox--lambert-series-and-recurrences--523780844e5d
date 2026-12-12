module

public import PrimePowersLambert.Weights

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def block (g A : ℕ) (S : Finset (ℕ × ℕ × ℤ)) (r : ℝ) (c : ℕ → ℕ → ℤ) (x W p : ℕ) :=
  localSum (slots g S) (shift A) (weight r c p) x W p

theorem window (g D A U x : ℕ) (S : Finset (ℕ × ℕ × ℤ)) (r J : ℝ) (c : ℕ → ℕ → ℤ)
    (hc : Regular D J c) (hr : 0 < r) (hr' : r ≤ 1) (hg : D ≤ g)
    (hplan : Plan g D A U x S) (hinf : ¬Summable (cost c))
    (hsmall : J*r^(4*g) ≤ 1/16)
    (hbudget : budget r J g * (1+4*((50*g:ℕ):ℝ)) < 1/1000) :
    ∃ R : ℕ, 10 ≤ R ∧ 16*g < R ∧ U < R ∧
      r^(12*g) * (∑ p ∈ primes c U R, (1:ℝ)/p) ≤ 1 ∧
      ∀ y : ℕ, ∀ α : ℝ, ∀ z : ℕ → ℤ, 1/100 ≤
        mean (R^16) (fun i => |total (primes c U R) (block g A S r c y (U^2)) i - α - z i|) := by
  obtain ⟨hs,hb,hz,_,hu,hu',_,_,_,_,_,hi⟩ := hplan
  let v := fun p => energy g S r c p / p
  have hlow : 0 < r^(12*g) := by positivity
  have hhigh : 0 ≤ budget r J g := by unfold budget; positivity
  have hv : ∀ p, active c p → ¬p ∣ U → r^(12*g)/p ≤ v p ∧ v p ≤ budget r J g / p := by
    intro p hp _
    obtain ⟨h₁,h₂⟩ := energy_bounds _ _ _ _ _ _ hc hr hr' hg hb hs p hp
    exact ⟨div_le_div_of_nonneg_right h₁ (by positivity),div_le_div_of_nonneg_right h₂ (by positivity)⟩
  obtain ⟨R,hR,h₁,h₂,h₃⟩ := crossing c hinf U (50*g) hu v _ _ hlow hhigh hbudget hv
  have h₄ : 10 ≤ R := by
    have hd := hc.1
    have ht : 4 ≤ 2^(50*g) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ 50*g)
    exact (by decide : 10 ≤ 2^4).trans ((Nat.pow_le_pow_right (by decide) ht).trans hR.le)
  have hL := (Nat.lt_two_pow_self (n := 50*g)).trans ((Nat.lt_two_pow_self (n := 2^(50*g))).trans hR)
  refine ⟨R,h₄,by omega,hu'.trans_lt hR,h₃,?_⟩
  intro y α z
  let Z := block g A S r c y (U^2)
  have hm : ∀ p ∈ primes c U R, Good p (Z p) ∧ moment p (Z p) 2 = v p := by
    intro p hp
    obtain ⟨h,hp',_⟩ := (primes_iff ..).mp hp
    exact local_statistics _ _ _ y (U^2) p h.1.pos
      ((h.1.coprime_iff_not_dvd.mpr hp').pow_right _) (hi p hp')
      (fun i hi' => (weight_bound g D S r J c hc hr hr' hb p i hi').trans hsmall)
      (weight_zero _ _ _ _ hz p)
  have hvar : variance (primes c U R) Z = ∑ p ∈ primes c U R, v p :=
    sum_congr rfl (fun p hp => (hm p hp).2)
  apply separation R _ Z h₄ (primes_card ..) _ (hvar.symm ▸ h₁) (hvar.symm ▸ h₂)
  intro p hp
  obtain ⟨h,_,hl⟩ := (primes_iff ..).mp hp
  exact ⟨h.1,hl,(hm p hp).1⟩

end PrimePowersLambert
