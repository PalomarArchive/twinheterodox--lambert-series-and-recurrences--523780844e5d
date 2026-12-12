module

public import LambertDigits.Normal

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def cell (b : ℕ) (m : Fin b) := arc (leftEnd b 1 m) (leftEnd b 1 (m.val+1))

def Matches (b : ℕ) (u v : UnitAddCircle) : Prop := ∀ m : Fin b, u ∈ cell b m ↔ v ∈ cell b m

def disagreement (b K : ℕ) : Set UnitAddCircle := {u | ¬ Matches b u (advance b K u)}

theorem measurable_miss {α : Type} [MeasurableSpace α] (b : ℕ) (hb : 2 ≤ b)
    (f g : α → UnitAddCircle) (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | ¬ Matches b (f x) (g x)} := by
  apply MeasurableSet.compl (s := {x | Matches b (f x) (g x)})
  unfold Matches
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hm : MeasurableSet (cell b i) :=
    measurable_arc _ _ (word_bounds b 1 i hb (by simp)).2.1
  exact MeasurableSet.iff (hm.preimage hf) (hm.preimage hg)

theorem measurable_disagreement (b K : ℕ) (hb : 2 ≤ b) :
    MeasurableSet (disagreement b K) :=
  measurable_miss _ hb id _ measurable_id (continuous_const_smul _).measurable

theorem stable (b : ℕ) (u : UnitAddCircle) (h : ∀ m, u ∉ frontier (cell b m)) :
    ∀ᶠ v in nhds u, Matches b u v := by
  apply eventually_all.mpr
  intro i
  by_cases hi : u ∈ cell b i
  · have hv := mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier hi).mpr (h i))
    exact (eventually_mem_set.mpr hv).mono fun _ hx => iff_of_true hi hx
  have h' : u ∈ (cell b i)ᶜ := hi
  have hv := mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier h').mpr
    (by rw [frontier_compl];exact h i))
  exact (eventually_mem_set.mpr hv).mono fun _ hx => iff_of_false hi hx

theorem off_cells (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) : ∀ᵐ u ∂law b a, ∀ m, u ∉ frontier (cell b m) := by
  apply ae_all_iff.mpr
  intro m
  have hz := atomless b a hb ha hi
  have h : law b a (frontier (cell b m)) = 0 :=
    measure_mono_null (arc_boundary _ _) (measure_union_null (hz _) (hz _))
  simpa [ae_iff] using h

theorem disagreement_frequency (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) (K : ℕ) :
    Tendsto (frequency b a (disagreement b K)) atTop
      (nhds ((law b a).real (disagreement b K))) := by
  apply frequency_limit _ _ hb ha _ (measurable_disagreement b K hb)
  have he : (fun u : UnitAddCircle => b • u)^[K] = (b^K • ·) := by
    induction K with
    | zero => funext; simp
    | succ k ih => funext x;rw [Function.iterate_succ_apply',ih,pow_succ',mul_smul]
  have hp := (invariant b a hb ha).iterate K
  rw [he] at hp
  have hu := off_cells b a hb ha hi
  suffices h : ∀ᵐ x ∂law b a, x ∉ frontier (disagreement b K) by simpa [ae_iff] using h
  filter_upwards [hu,hp.quasiMeasurePreserving.ae hu] with u hx hy
  have h : ∀ᶠ v in nhds u, v ∈ disagreement b K ↔ u ∈ disagreement b K := by
    filter_upwards [stable b u hx,(continuous_const_smul (b^K)).continuousAt.eventually
      (stable b _ hy)] with v hv hw
    apply not_congr
    exact forall_congr' fun i => iff_congr (hv i).symm (hw i).symm
  by_cases hs : u ∈ disagreement b K
  · exact (mem_interior_iff_notMem_frontier hs).mp
      (mem_interior_iff_mem_nhds.mpr (h.mono fun _ he => he.mpr hs))
  rw [← frontier_compl]
  exact (mem_interior_iff_notMem_frontier (show u ∈ (disagreement b K)ᶜ from hs)).mp
    (mem_interior_iff_mem_nhds.mpr (h.mono fun _ he => mt he.mp hs))

end LambertDigits
