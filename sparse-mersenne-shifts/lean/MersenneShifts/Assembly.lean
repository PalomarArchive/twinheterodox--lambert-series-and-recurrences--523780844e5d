module
public import MersenneShifts.Prefixes
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

theorem agree {v : ℕ → Word} {m : ℕ → ℕ} {C : ℕ}
    (hn : ∀ k, Next C (v k) (v (k+1)) (m k) (m (k+1))) {i k : ℕ} (hi : i ≤ m k) :
    v i i = v k i := by
  have hm : StrictMono m := strictMono_nat_of_lt_succ (fun k => (hn k).larger)
  have h : ∀ a b, a ≤ b → i ≤ m a → v b i = v a i := by
    intro a b hab hia
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hb ih =>
      exact ((hn b).same i (hia.trans (hm.monotone hb))).trans ih
  rcases le_total k i with hki|hik
  · exact h _ _ hki hi
  · exact (h _ _ hik (hm.id_le i)).symm

theorem transfer {x : ℝ} {u v : Word} {n : ℕ} (h : Ready x u n)
    (he : ∀ i ≤ n, v i = u i) : Ready x v n := by
  have htot : totalAt v n = totalAt u n := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  refine ⟨fun i hi => by rw [he i hi]; exact h.valid i hi,
    fun i hi => by rw [he i hi]; exact h.alphabet i hi,?_,?_,htot ▸ h.positive,?_⟩
  · intro i j hij hj
    rw [he i (by omega),he j hj]
    exact h.spaced i j hij hj
  · intro i hi
    rw [he i hi]
    exact h.legal i hi
  · rw [htot]; exact h.room

def Sparse (x : ℝ) (B N : ℕ) : Prop :=
  ∃ u : Word, Expansion x u ∧ (∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4) ∧
    (∀ i j : ℕ, i < j → 1 < u i → 1 < u j → 2*i ≤ j+2) ∧
    ∀ X ≥ N, (count u X:ℝ) ≤ 9 * B * (Real.log X / Real.log (Real.log X))

theorem assemble {x : ℝ} {v : ℕ → Word} {m : ℕ → ℕ} {C B N : ℕ}
    (hr : ∀ k, Ready x (v k) (m k))
    (hn : ∀ k, Next C (v k) (v (k+1)) (m k) (m (k+1)))
    (h0 : 1 < Real.log (m 0)) (hb : m 0 + 1 + C ≤ B) (hN : m 0 ≤ N) :
    Sparse x B N := by
  have hm : StrictMono m := strictMono_nat_of_lt_succ (fun k => (hn k).larger)
  let u : Word := fun i => v i i
  have hu k : Ready x u (m k) := transfer (hr k) (fun _ hi => agree hn hi)
  refine ⟨u,full_sum hm hu,fun i => (hu i).alphabet i (hm.id_le i),
    fun i j hij => (hu j).spaced i j hij (hm.id_le j),?_⟩
  intro X hX
  have ex : ∃ k, X < m k := ⟨X+1,Nat.lt_of_succ_le (hm.id_le (X+1))⟩
  obtain ⟨k,hk,hk'⟩ : ∃ k, m k ≤ X ∧ X < m (k+1) := by
    have h := Nat.find_spec ex
    cases e : Nat.find ex with
    | zero => rw [e] at h; exact (h.not_ge (hN.trans hX)).elim
    | succ k =>
      rw [e] at h
      exact ⟨k,le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega)),h⟩
  have hl : 0 < (m 0:ℝ) := by
    by_contra! hh
    rw [le_antisymm hh (by positivity),Real.log_zero] at h0
    linarith
  have hlX := h0.trans_le (Real.log_le_log hl (show (m 0:ℝ) ≤ X by exact_mod_cast hN.trans hX))
  apply budget h0.le (fun i => (hn i).growth) hk _ hlX
  have hcount (j : ℕ) : count (v j) (m j) ≤ m 0 + 1 + C*j := by
    induction j with
    | zero =>
      simp only [mul_zero, add_zero,count]
      exact (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_range _))
    | succ j ih =>
      rw [Nat.mul_succ]
      have := (hn j).cost
      omega
  have hsub : count u X ≤ count (v (k+1)) (m (k+1)) := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi1
    have he : u i = v (k+1) i := agree hn (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),he ▸ hi2⟩
  exact hsub.trans ((hcount _).trans (by nlinarith [Nat.mul_le_mul_right (k+1) hb]))

/-- A single bounded-cost extension, stated uniformly for all sufficiently late prefixes. -/
def Advance (C N : ℕ) := ∀ (x : ℝ) (u : Word) (m : ℕ), N ≤ m → Ready x u m →
    ∃ v n, Ready x v n ∧ Next C u v m n

theorem from_advance {C N : ℕ} (step : Advance C N) :
    ∃ B N' : ℕ, ∀ x, Target x → Sparse x B N' := by
  obtain ⟨M,hM,hlog⟩ := ((eventually_ge_atTop (N+4)).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1))).exists
  change 1 < Real.log (M:ℝ) at hlog
  refine ⟨2*M+1+C,2*M,?_⟩
  intro x hx
  obtain ⟨u,m,hl,hu,hr⟩ := base hx (show 4 ≤ M by omega)
  let State := {p : Word × ℕ // N ≤ p.2 ∧ Ready x p.1 p.2}
  have cont (p : State) : ∃ q : State, Next C p.val.1 q.val.1 p.val.2 q.val.2 := by
    obtain ⟨v,n,hv,hn⟩ := step x _ _ p.property.1 p.property.2
    exact ⟨⟨(v,n),p.property.1.trans hn.larger.le,hv⟩,hn⟩
  choose f hf using cont
  let p : State := ⟨(u,m),by change N ≤ m; omega,hr⟩
  let seq : ℕ → State := fun k => f^[k] p
  have go (k : ℕ) : seq (k+1) = f (seq k) := Function.iterate_succ_apply' f k p
  refine assemble (v:=fun k => (seq k).val.1) (m:=fun k => (seq k).val.2)
    (C:=C) (fun k => (seq k).property.2) (fun k => by rw [go]; exact hf _) ?_ ?_ hu
  · change 1 < Real.log (m:ℝ)
    exact hlog.trans_le (Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) (by exact_mod_cast hl))
  · change m + 1 + C ≤ _
    omega

end MersenneShifts.Stages
