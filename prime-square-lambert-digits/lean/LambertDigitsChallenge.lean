module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Dynamics.Ergodic.Action.OfMinimal
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.ZMod

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

abbrev Residues := (d : ℕ) → ZMod (d+1)

def compatible : AddSubgroup Residues :=
  (AddSubgroup.zmultiples (1:Residues)).topologicalClosure

abbrev Ω := ↥compatible

instance : MeasurableSpace Ω := borel Ω

instance : BorelSpace Ω := ⟨rfl⟩

instance : CompactSpace Ω := isCompact_iff_compactSpace.mp
  (AddSubgroup.isClosed_topologicalClosure _).isCompact

def step : Ω := ⟨1,AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples _)⟩

def allResidues : TopologicalSpace.PositiveCompacts Ω :=
  ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩

def uniform : Measure Ω := Measure.addHaarMeasure allResidues

instance : IsProbabilityMeasure uniform := ⟨Measure.addHaarMeasure_self (K₀ := allResidues)⟩

instance : uniform.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

instance : SecondCountableTopology Ω := by
  have : ∀ n : ℕ, SecondCountableTopology (ZMod (n+1)) := fun n => by infer_instance
  have : SecondCountableTopology Residues := by unfold Residues;infer_instance
  exact inferInstanceAs (SecondCountableTopology (↥(compatible : Set Residues)))

def residue (d : ℕ) (x : Ω) : ℕ :=
  match d with
  | 0 => 0
  | k+1 => (x.val k).val

theorem continuous_residue (d : ℕ) : Continuous (residue d) := by
  cases d with
  | zero => exact continuous_const
  | succ k =>
    exact (continuous_of_discreteTopology (f:=fun z : ZMod (k+1) => z.val)).comp
      ((continuous_apply k).comp continuous_subtype_val)

def weight (a : ℕ → ℤ) (d : ℕ) : ℝ := |(a d:ℝ)| / d

def phase (b d n : ℕ) : ℝ := (b:ℝ)^(n%d) / ((b:ℝ)^d-1)

def randomTerm (b : ℕ) (a : ℕ → ℤ) (d : ℕ) (x : Ω) : ℝ :=
  (a d:ℝ) * phase b d (residue d x)

def randomSum (b : ℕ) (a : ℕ → ℤ) (x : Ω) : ℝ :=
  ∑' d, randomTerm b a d x

def value (b : ℕ) (a : ℕ → ℤ) : ℝ := ∑' d, (a d:ℝ) / ((b:ℝ)^d-1)

theorem term_continuous (b : ℕ) (a : ℕ → ℤ) (d : ℕ) :
    Continuous (randomTerm b a d) := by
  exact continuous_const.mul ((continuous_of_discreteTopology (f := phase b d)).comp
    (continuous_residue d))

def point (b : ℕ) (a : ℕ → ℤ) (x : Ω) : UnitAddCircle := ↑(randomSum b a x)

def law (b : ℕ) (a : ℕ → ℤ) : Measure UnitAddCircle := uniform.map (point b a)

def orbit (b : ℕ) (a : ℕ → ℤ) (n : ℕ) : UnitAddCircle := b^n • (value b a : UnitAddCircle)

def advance (b K : ℕ) (u : UnitAddCircle) := b^K • u

def finiteSum (b : ℕ) (a : ℕ → ℤ) (N : ℕ) (x : Ω) : ℝ :=
  ∑ d ∈ range N, randomTerm b a d x

theorem measurable_point (b : ℕ) (a : ℕ → ℤ) : Measurable (point b a) :=
  (AddCircle.continuous_mk' (1:ℝ)).measurable.comp
    (Measurable.tsum (fun d => (term_continuous b a d).measurable))

instance (b : ℕ) (a : ℕ → ℤ) : IsProbabilityMeasure (law b a) :=
  ⟨by rw [law,Measure.map_apply (measurable_point b a) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

def average (N : ℕ) (g : ℕ → ℝ) : ℝ := (∑ n ∈ range N, g n) / N

def samplePoint (b : ℕ) (a : ℕ → ℤ) (N : ℕ) (x : Ω) :=
  orbit b a (residue (N+1) x)

theorem sample_measurable (b : ℕ) (a : ℕ → ℤ) (N : ℕ) : Measurable (samplePoint b a N) :=
  ((continuous_of_discreteTopology (f := orbit b a)).comp (continuous_residue (N+1))).measurable

def empirical (b : ℕ) (a : ℕ → ℤ) (N : ℕ) : ProbabilityMeasure UnitAddCircle :=
  ⟨uniform.map (samplePoint b a N), ⟨by
    rw [Measure.map_apply (sample_measurable b a N) MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩

open scoped Classical

def frequency (b : ℕ) (a : ℕ → ℤ) (S : Set UnitAddCircle) (N : ℕ) : ℝ :=
  ((range N).filter fun i => orbit b a i ∈ S).card / (N:ℝ)

def arc (u v : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ico u v

def leftEnd (b h m : ℕ) : ℝ := m / (b:ℝ)^h

def positions (b h m : ℕ) (y : ℝ) (N : ℕ) : ℝ :=
  ((range N).filter fun n => Int.fract ((b:ℝ)^n*y) ∈ Set.Ico (leftEnd b h m)
    (leftEnd b h (m+1))).card / (N:ℝ)

def probability (b : ℕ) (a : ℕ → ℤ) (h m : ℕ) : ℝ :=
  (law b a).real (arc (leftEnd b h m) (leftEnd b h (m+1)))

open scoped Classical

def selection (D : Set ℕ) (d : ℕ) : ℤ := if d ∈ D then 1 else 0

def Sparse (D : Set ℕ) : Prop :=
  D.Infinite ∧ (∀ d ∈ D, 2 ≤ d) ∧ D.Pairwise Nat.Coprime ∧ Summable (weight (selection D))

def squares : Set ℕ := (fun p : ℕ => p^2) '' {p | Nat.Prime p}

def part (b : ℕ) (a : ℕ → ℤ) (x : Ω) : ℝ := Int.fract (randomSum b a x)

def coeff := selection squares

def grid (k J : ℕ) (x : Ω) : ℝ :=
  ∑ d ∈ range J, (⌊(2:ℝ)^k * randomTerm 2 coeff d x⌋:ℝ) / 2^k

def rounded (k J n : ℕ) : ℝ :=
  ∑ d ∈ range J, (⌊(2:ℝ)^k * ((coeff d:ℝ) * phase 2 d n)⌋:ℝ) / 2^k

def wrap (q z : ℝ) : ℝ := if 1-q ≤ Int.fract z then 1 else 0

def cut : ℕ := 12000^2+1

def massMean (J : ℕ) : ℝ :=
  average J.factorial (fun n => Int.fract (rounded 14 J n))

def wrapMean (J : ℕ) : ℝ :=
  average J.factorial (fun n => wrap (682/16384) (rounded 14 J n))

def cell (b : ℕ) (m : Fin b) := arc (leftEnd b 1 m) (leftEnd b 1 (m.val+1))

def Matches (b : ℕ) (u v : UnitAddCircle) : Prop := ∀ m : Fin b, u ∈ cell b m ↔ v ∈ cell b m

def disagreement (b K : ℕ) : Set UnitAddCircle := {u | ¬ Matches b u (advance b K u)}

theorem prime_blocks (h m : ℕ) (hm : m < 2^h) :
    0 < probability 2 (selection squares) h m ∧
    Tendsto (positions 2 h m (value 2 (selection squares))) atTop
      (nhds (probability 2 (selection squares) h m)) := by
  sorry

theorem binary_mean (a : ℕ → ℤ) (ha : Summable (weight a)) :
    probability 2 a 1 1 = ∫ x, part 2 a x ∂uniform := by
  sorry

theorem grid_error (k J : ℕ) :
    (∫ x, randomSum 2 coeff x - grid k J x ∂uniform) =
      (∑ d ∈ range J, weight coeff d) / 2^k + ∑' d, weight coeff (d+J) := by
  sorry

theorem grid_average (k J : ℕ) (f : ℝ → ℝ) :
    (∫ x, f (grid k J x) ∂uniform) =
      average J.factorial (fun n => f (rounded k J n)) := by
  sorry

theorem square_tail (L : ℕ) (hL : 0 < L) :
    (∑' d, weight coeff (d+(L^2+1))) ≤ 1/(L:ℝ) := by
  sorry

theorem enclosure (k J : ℕ) (q : ℝ) (hq : 0 < q) :
    let U := randomSum 2 coeff
    let Z := grid k J
    let R := ∫ x, U x - Z x ∂uniform
    let v := ∫ x, Int.fract (Z x) ∂uniform
    let w := ∫ x, wrap q (Z x) ∂uniform
    v - w - R/q ≤ probability 2 coeff 1 1 ∧ probability 2 coeff 1 1 ≤ v + R := by
  sorry

theorem propagation (J L : ℕ) (hL : 0 < L) (hJ : J ≤ L^2+1)
    (P T : ℝ) (hp : ∑ d ∈ range J, weight coeff d ≤ P)
    (ht : ∑ d ∈ range (L^2+1-J), weight coeff (d+J) ≤ T) :
    let η := P/2^14 + T + 1/L
    massMean J - wrapMean J - η/(682/16384) ≤ probability 2 coeff 1 1 ∧
    probability 2 coeff 1 1 ≤ massMean J + η := by
  sorry

theorem prime_bounds
    (hp : ∑ d ∈ range cut, weight coeff d ≤ 1/2)
    (ht : ∑ d ∈ range (500000^2+1-cut), weight coeff (d+cut) ≤ 558038040/2^46)
    (hm : 443929954002424257/(16384*2^46) ≤ massMean cut ∧
      massMean cut ≤ 443929954002424257/(16384*2^46) + 11623950/2^46)
    (hw : wrapMean cut ≤ 46017897314/2^46 + 11623950/2^46) :
    383422/1000000 ≤ probability 2 coeff 1 1 ∧ probability 2 coeff 1 1 ≤ 385089/1000000 := by
  sorry

theorem independent_residues (D : Set ℕ) (hd : Sparse D) (S : Finset ℕ) (hs : ↑S ⊆ D)
    (r : ℕ → ℕ) (hr : ∀ d ∈ S, r d < d) :
    uniform.real {x | ∀ d ∈ S, residue d x = r d} = 1 / ((∏ d ∈ S, d : ℕ):ℝ) := by
  sorry

theorem sparse_irrational (b : ℕ) (D : Set ℕ) (hb : 2 ≤ b) (hd : Sparse D) :
    Irrational (value b (selection D)) := by
  sorry

theorem full_support (b : ℕ) (D : Set ℕ) (hb : 2 ≤ b) (hd : Sparse D) :
    (law b (selection D)).support = Set.univ := by
  sorry

theorem all_blocks (b : ℕ) (D : Set ℕ) (hb : 2 ≤ b) (hd : Sparse D)
    (h m : ℕ) (hm : m < b^h) :
    0 < probability b (selection D) h m ∧
    Tendsto (positions b h m (value b (selection D))) atTop
      (nhds (probability b (selection D) h m)) := by
  sorry

theorem random_convergence (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b)
    (ha : Summable (weight a)) : ∀ᵐ x ∂uniform, Summable (fun d => randomTerm b a d x) := by
  sorry

theorem distribution (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    Tendsto (empirical b a) atTop (nhds (⟨law b a,inferInstance⟩ : ProbabilityMeasure UnitAddCircle)) := by
  sorry

theorem invariant (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    MeasurePreserving (b • ·) (law b a) (law b a) := by
  sorry

theorem ergodic_law (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    Ergodic (b • ·) (law b a) := by
  sorry

theorem mean_rigidity (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    Tendsto (fun J : ℕ => ∫ u : UnitAddCircle, ‖(b^J.factorial-1) • u‖ ∂law b a)
      atTop (nhds 0) := by
  sorry

theorem singular (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    (law b a).MutuallySingular volume := by
  sorry

theorem support_orbit (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    (law b a).support = closure (Set.range (orbit b a)) := by
  sorry

theorem atomless_iff (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    (∀ x : UnitAddCircle, law b a {x} = 0) ↔ Irrational (value b a) := by
  sorry

theorem block_limit (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) (h m : ℕ) (hm : m < b^h) :
    Tendsto (positions b h m (value b a)) atTop (nhds (probability b a h m)) := by
  sorry

theorem occurring (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) (h m n : ℕ)
    (hn : Int.fract ((b:ℝ)^n*value b a) ∈ Set.Ico (leftEnd b h m) (leftEnd b h (m+1))) :
    0 < probability b a h m := by
  sorry

theorem nonnormal (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) :
    ¬ ∀ h m : ℕ, m < b^h →
      Tendsto (positions b h m (value b a)) atTop (nhds (1/(b:ℝ)^h)) := by
  sorry

theorem disagreement_frequency (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) (K : ℕ) :
    Tendsto (frequency b a (disagreement b K)) atTop
      (nhds ((law b a).real (disagreement b K))) := by
  sorry

theorem shift_limit (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) (K : ℕ → ℕ)
    (hk : ∀ d : ℕ, 0 < d → a d ≠ 0 → ∀ᶠ j in atTop, d ∣ K j) :
    Tendsto (fun j => (law b a).real (disagreement b (K j))) atTop (nhds 0) := by
  sorry

end LambertDigits
