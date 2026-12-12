module

public import PrimePowersLambert.Configuration

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def differences {ι : Type} (S : Finset ι) (f : ι → ℕ) : ℕ :=
  ∏ i ∈ S, ∏ j ∈ S, max 1 (f i - f j)

theorem differences_pos {ι : Type} (S : Finset ι) (f : ι → ℕ) : 0 < differences S f := by
  exact prod_pos fun _ _ => prod_pos fun _ _ => lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)

theorem differences_dvd {ι : Type} {S : Finset ι} (f : ι → ℕ)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (h : f j < f i) :
    f i - f j ∣ differences S f := by
  have h₁ := dvd_prod_of_mem (fun t => max 1 (f i - f t)) hj
  rw [max_eq_right (by omega : 1 ≤ f i - f j)] at h₁
  exact h₁.trans (dvd_prod_of_mem (fun u => ∏ t ∈ S, max 1 (f u - f t)) hi)

theorem differences_le {ι : Type} (S : Finset ι) (f : ι → ℕ) (B : ℕ)
    (hb : 0 < B) (h : ∀ i ∈ S, f i ≤ B) : differences S f ≤ (B^S.card)^S.card := by
  calc
    _ ≤ ∏ _i ∈ S, ∏ _j ∈ S, B := by
      apply prod_le_prod; intro i hi
      apply prod_le_prod; intro j _
      exact max_le hb ((Nat.sub_le ..).trans (h i hi))
    _ = _ := by simp

theorem inject_mod {ι : Type} {S : Finset ι} (f : ι → ℕ) (hi : Set.InjOn f (S : Set ι))
    {p : ℕ} (hp : ¬p ∣ differences S f) : Set.InjOn (fun i => f i % p) (S : Set ι) := by
  intro i h₁ j h₂ h
  rcases lt_trichotomy (f i) (f j) with l|l|l
  · exact (hp ((Nat.ModEq.dvd' (show f i ≡ f j [MOD p] from h)).trans
      (differences_dvd f h₂ h₁ l))).elim
  · exact hi h₁ h₂ l
  exact (hp ((Nat.ModEq.dvd' (show f j ≡ f i [MOD p] from h.symm)).trans
    (differences_dvd f h₁ h₂ l))).elim

def dilation (A : ℕ) (i : ℕ × ℕ × ℤ) := 1 + A*i.1

theorem pair_coprime (A : ℕ) (S : Finset (ℕ × ℕ × ℤ))
    (ha : differences S Prod.fst ∣ A) (hu : Set.InjOn Prod.fst (S : Set (ℕ × ℕ × ℤ))) :
    (S : Set (ℕ × ℕ × ℤ)).Pairwise (Function.onFun Nat.Coprime (dilation A)) := by
  have hs : ∀ i ∈ S, ∀ j ∈ S, i.1 < j.1 → Nat.Coprime (dilation A i) (dilation A j) := by
    intro i hi j hj h
    have hg : (dilation A i).Coprime A := by
      apply Nat.Coprime.of_dvd_right (dvd_mul_right A i.1)
      rw [dilation,Nat.coprime_add_self_left];exact Nat.coprime_one_left _
    apply Nat.coprime_of_dvd'
    intro p _ hp hq
    have h₁ : p ∣ A*(j.1-i.1) := by
      have h₂ := Nat.dvd_sub hq hp
      rwa [dilation,dilation,Nat.add_sub_add_left,← Nat.mul_sub] at h₂
    have h₂ := (Nat.Coprime.of_dvd_left hp hg).dvd_of_dvd_mul_left h₁
    have h₃ := h₂.trans ((differences_dvd Prod.fst hj hi h).trans ha)
    exact (Nat.coprime_self _).mp (Nat.Coprime.of_dvd_right h₃
      (Nat.Coprime.of_dvd_left hp hg)) ▸ dvd_refl _
  intro i hi j hj hn
  rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h => hn (hu hi hj h)) with h|h
  · exact hs i hi j hj h
  exact (hs j hj i hi h).symm

theorem simultaneous (A U : ℕ) (S : Finset (ℕ × ℕ × ℤ))
    (ha : differences S Prod.fst ∣ A) (hu : Set.InjOn Prod.fst (S : Set (ℕ × ℕ × ℤ)))
    (hp : 0 < U) (hd : A ∣ U) (hq : ∀ i ∈ S, dilation A i ∣ U) :
    ∃ x < U, A ∣ x ∧ ∀ i ∈ S, x ≡ A*i.2.1 [MOD dilation A i] := by
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset (fun i => i.2.1) (dilation A) S
    (fun _ _ => by unfold dilation;omega) (pair_coprime A S ha hu)
  have h := Nat.mod_modEq (A*z) U
  exact ⟨_,Nat.mod_lt _ hp,(h.dvd_iff hd).mpr (dvd_mul_right ..),fun i hi =>
    (h.of_dvd (hq i hi)).trans ((hz i hi).mul_left A)⟩

end PrimePowersLambert
