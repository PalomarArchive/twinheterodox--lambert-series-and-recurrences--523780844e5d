module

public import RareRepeats.Survivors

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Filter

theorem choice (hp : PrimeEstimate) : ∃ d, 0 < d ∧ ∀ᶠ N in atTop, Success d N := by
  obtain ⟨H,hs⟩ := dim_exists
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((wide hp H).and (eventually_ge_atTop 1000001))
  have hl := (ha a le_rfl).2
  obtain ⟨B,hB⟩ := Early.eventual (2^a)
  have hd : 160000000 ≤ D H := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨D H,by omega,?_⟩
  filter_upwards [eventually_ge_atTop 40, (depths (d:=D H) (by omega)).eventually
    (eventually_ge_atTop a),levels.eventually (eventually_ge_atTop (10*(B+100))),hB]
    with N hn hz hx hb s hg e α am
  obtain ⟨hc,sp,hw⟩ := hg
  let p := Good N (horizon (D H) N) e α
  have htot := total hs (by omega) hz hn (fun r hr => (ha r hr).1) (hb e α)
    (sp.mono (filter_subset (fun i => ¬p i) s)) (fun i hi => hw i (mem_filter.mp hi).1)
    am (fun i hi => (mem_filter.mp hi).2)
  have hu : depth (D H) N * 160000000 ≤ Nat.log 2 N :=
    (Nat.mul_le_mul_left _ hd).trans (Nat.div_mul_le_self _ _)
  have hv : (10000*Nat.log 2 N / (a-1))*1000000 ≤ 10000*Nat.log 2 N :=
    (Nat.mul_le_mul_left _ (by omega : 1000000 ≤ a-1)).trans (Nat.div_mul_le_self _ _)
  change 2 ≤ (s.filter p).card
  have he := card_filter_add_card_filter_not (s:=s) p
  omega

end Trial
end RareRepeats
