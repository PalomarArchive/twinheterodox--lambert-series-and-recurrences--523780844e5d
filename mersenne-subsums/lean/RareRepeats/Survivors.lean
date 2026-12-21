module

public import RareRepeats.Budget

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Filter

def depth (d N : ℕ) := Nat.log 2 N / d

def horizon (d N : ℕ) := 2^depth d N * N

theorem levels : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem depths {d : ℕ} (hd : 0 < d) : Tendsto (depth d) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [levels.eventually (eventually_ge_atTop (k*d))] with n hn
  exact (Nat.le_div_iff_mul_le hd).mpr hn

theorem total {s : Finset ℕ} {N H K a B : ℕ} {e : Bool} {α : ℝ}
    (hs : Dim H) (ha : 2 ≤ a) (hz : a ≤ depth (D H) N) (hn : 40 ≤ N)
    (hw : ∀ r ≥ a, Wide H r)
    (he : ∀ u : Finset ℕ, (∀ i ∈ u, ¬ Early.Late N (2^a) e α i) → u.card ≤ B)
    (sp : Spaced N K s) (h : ∀ i ∈ s, Window N i) (am : Amplitude N e α)
    (bad : ∀ i ∈ s, ¬ Good N (horizon (D H) N) e α i) :
    s.card ≤ B + 20*(K/(a-1) + (depth (D H) N+1)) := by
  let z := depth (D H) N
  let p := Early.Late N (2^a) e α
  have h1 := he (s.filter (fun i => ¬p i)) fun i hi => (mem_filter.mp hi).2
  have h2 : (s.filter p).card ≤ 20*(K/(a-1) + (z+1)) := by
    refine stages (e:=e) (α:=α) ha hz (by omega) hs ?_ (sp.mono (filter_subset _ _)) ?_
    · intro r hr
      obtain ⟨h1',h2'⟩ := mem_Ico.mp hr
      refine ⟨hw r h1',?_⟩
      have hr' : r ≤ depth (D H) N := Nat.le_of_lt_succ h2'
      have hd : 0 < D H := by unfold D; positivity
      rw [depth,Nat.le_div_iff_mul_le hd,mul_comm] at hr'
      exact (Nat.pow_le_pow_right (by decide) hr').trans (Nat.pow_log_le_self _ (by omega))
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    have ht : start N ≤ horizon (D H) N := by
      have h2' : 2 ≤ 2^z := Nat.le_self_pow (by unfold z;omega) _
      have := Nat.mul_le_mul_right N h2'
      change start N ≤ 2^z*N
      unfold start
      omega
    obtain ⟨m,hm,f,hf⟩ := failed hn (h i hi) am ht (bad i hi)
    exact ⟨m,hl m f hf,hm,f,hf⟩
  rw [← card_filter_add_card_filter_not (s:=s) p,add_comm]
  exact add_le_add h1 h2

def Grid (N : ℕ) (s : Finset ℕ) :=
  Nat.log 2 N ≤ s.card ∧ Spaced N (10000*Nat.log 2 N) s ∧ ∀ i ∈ s, Window N i

def Success (d N : ℕ) :=
  ∀ s, Grid N s → ∀ e α, Amplitude N e α →
    2 ≤ (s.filter (Good N (horizon d N) e α)).card

end Trial
end RareRepeats
