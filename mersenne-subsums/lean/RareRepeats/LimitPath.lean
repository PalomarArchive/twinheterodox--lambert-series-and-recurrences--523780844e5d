module

public import RareRepeats.Path

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path
open Filter Topology

structure Walk (P : Plan) (x : ℝ) where
  u : ℕ → State
  ok : ∀ n, Valid P x (u n)
  step : ∀ n, Move P (u n).h (rest P x (u n))
  next : ∀ n, u (n+1) = (step n).put (u n)

namespace Walk
variable {P : Plan} {x : ℝ} (w : Walk P x) {n m i : ℕ}

def h (n : ℕ) := (w.u n).h
def k (n : ℕ) := (w.step n).k
def a (i : ℕ) := (w.u i).a i
def b (i : ℕ) := (w.u i).b i

theorem initial (n : ℕ) : 40 ≤ w.h n := (w.ok n).1.1
theorem next_h (n : ℕ) : w.h (n+1) = (w.step n).t := by rw [h,w.next];rfl

theorem increasing : StrictMono w.h := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [w.next_h]
  exact (w.step n).progress

theorem top : Tendsto w.h atTop atTop := w.increasing.tendsto_atTop

theorem bound (n : ℕ) : n ≤ w.h n := w.increasing.id_le n

theorem fixed_a (nm : n ≤ m) (hi : i ≤ w.h n) : (w.u m).a i = (w.u n).a i := by
  induction m,nm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have hx : i ≤ (w.u m).h := hi.trans (w.increasing.monotone h)
    rw [w.next]
    simp [Move.put,hx,ih]

theorem fixed_b (nm : n ≤ m) (hi : i ≤ edge (w.h n)) : (w.u m).b i = (w.u n).b i := by
  induction m,nm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have hx : i ≤ edge (w.u m).h := hi.trans (edge_mono (w.increasing.monotone h))
    rw [w.next]
    simp [Move.put,hx,ih]

theorem at_a (hi : i ≤ w.h n) : w.a i = (w.u n).a i := by
  rcases le_total i n with h|h
  · exact (w.fixed_a h (w.bound i)).symm
  exact w.fixed_a h hi

theorem at_b (hi : i ≤ edge (w.h n)) : w.b i = (w.u n).b i := by
  rcases le_total i n with h|h
  · exact (w.fixed_b h ((w.bound i).trans (edge_ge _))).symm
  exact w.fixed_b h hi

theorem amount (n) :
    Live (w.h n) (x - partialSum w.a (w.h n) - tab P.charge w.b (edge (w.h n))) := by
  have h1 : partialSum w.a (w.h n) = partialSum (w.u n).a (w.h n) := by
    rw [←cost_prefix,←cost_prefix]
    exact cost_congr fun i _ hi => by rw [digit,digit,w.at_a hi]
  have h2 : tab P.charge w.b (edge (w.h n)) = tab P.charge (w.u n).b (edge (w.h n)) :=
    cost_congr fun i _ hi => by rw [take,take,w.at_b hi]
  rw [h1,h2]
  exact (w.ok n).2

theorem limit (hz : P.charge 0 = 0) (hs : Summable P.charge) :
    x = subsum w.a + ∑' i, take P.charge w.b i := by
  have ht : Summable (take P.charge w.b) := by
    apply (hs.indicator {i | w.b i = true}).congr
    intro i
    simp [take,Set.indicator]
  have hb : Tendsto (fun n => tab P.charge w.b (edge (w.h n))) atTop
      (𝓝 (∑' i, take P.charge w.b i)) := by
    have he : Tendsto (fun n => edge (w.h n)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => (edge_ge (w.h n)).trans (Nat.le_succ _)) w.top
    apply (ht.hasSum.tendsto_sum_nat.comp he).congr'
    filter_upwards with n
    simp only [Function.comp_apply,tab,cost]
    rw [show range (edge (w.h n)+1) = Icc 0 (edge (w.h n)) by ext i;simp]
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp [take,hz]
  have ha : Tendsto (fun n => partialSum w.a (w.h n)) atTop (𝓝 (subsum w.a)) :=
    (summ w.a).hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n => Nat.le_succ (w.h n)) w.top)
  have hu := squeeze_zero (fun n => (w.amount n).1.le) (fun n => (w.amount n).2) (rzero.comp w.top)
  have he := tendsto_nhds_unique ((tendsto_const_nhds (x:=x) |>.sub ha).sub hb) hu
  linarith

end Walk
end Path
end RareRepeats
