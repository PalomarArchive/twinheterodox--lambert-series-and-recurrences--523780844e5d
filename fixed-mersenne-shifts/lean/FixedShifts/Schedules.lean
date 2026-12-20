module
public import FixedShifts.Sparse

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset Filter

theorem fixed (k b : ℕ) (hk : 2000 ≤ k) :
    ∃ F : Schedule, b ≤ F.start ∧ (∀ i, F.K i = k) ∧
      ∀ N, #(through F.pattern N) ≤ price k * Nat.log 2 N := by
  obtain ⟨S⟩ := setting_exists
  obtain ⟨n,hn⟩ := eventually_atTop.1 (S.eventually_ready k)
  let F : Schedule := ⟨S,fun _ => k,max b n,monotone_const,fun _ _ => hk,
    fun i hi => hn i ((le_max_right b n).trans hi)⟩
  refine ⟨F,le_max_left _ _,fun _ => rfl,fun N => ?_⟩
  exact_mod_cast F.count (N:=N) (Nat.cast_nonneg (price k)) (fun _ _ _ => le_rfl)

theorem vary (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) (b : ℕ) :
    ∃ F : Schedule, b ≤ F.start ∧ Tendsto F.K atTop atTop ∧
      ∀ᶠ N in atTop, (#(through F.pattern N):ℝ) ≤ g N * Nat.log 2 N := by
  obtain ⟨S⟩ := setting_exists
  have h (k : ℕ) : ∀ᶠ i in atTop, S.Ready k i ∧ ∀ N ≥ i, (price k:ℝ) ≤ g N := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hg.eventually (eventually_ge_atTop (price k:ℝ)))
    filter_upwards [S.eventually_ready k,eventually_ge_atTop m] with i hi hu
    exact ⟨hi,fun N hN => hm N (hu.trans hN)⟩
  obtain ⟨K,mono,ht,_,ha⟩ := slow _ h
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ha.and (ht.eventually (eventually_ge_atTop 2000)))
  let F : Schedule := ⟨S,K,max b n,mono,
    fun i hi => (hn i ((le_max_right b n).trans hi)).2,
    fun i hi => (hn i ((le_max_right b n).trans hi)).1.1⟩
  refine ⟨F,le_max_left _ _,ht,?_⟩
  filter_upwards [hg.eventually (eventually_ge_atTop 0)] with N hN
  exact F.count hN fun i hi hc => (hn i ((le_max_right b n).trans hi)).1.2 N
    ((F.ok i hi).level.2.1.le.trans hc)

end FixedShifts.Screen
