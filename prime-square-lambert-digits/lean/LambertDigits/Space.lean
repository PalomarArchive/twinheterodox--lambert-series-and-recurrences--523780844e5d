module

public import SparseLambert.Relations
public import Mathlib.Dynamics.Ergodic.Action.OfMinimal
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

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

theorem dense_steps : DenseRange (fun z : ℤ => z • step) := by
  intro x
  apply closure_subtype.mpr
  have he : Subtype.val '' (Set.range (fun z : ℤ => z • step)) =
      (AddSubgroup.zmultiples (1:Residues) : Set Residues) := by
    rw [← Set.range_comp,AddSubgroup.coe_zmultiples]
    rfl
  rw [he,← AddSubgroup.topologicalClosure_coe]
  exact x.property

instance : SecondCountableTopology Ω := by
  have : ∀ n : ℕ, SecondCountableTopology (ZMod (n+1)) := fun n => by infer_instance
  have : SecondCountableTopology Residues := by unfold Residues;infer_instance
  exact inferInstanceAs (SecondCountableTopology (↥(compatible : Set Residues)))

theorem ergodic : Ergodic (step + ·) uniform := by
  exact ergodic_add_left_of_denseRange_zsmul dense_steps uniform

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

theorem residue_lt (d : ℕ) (hd : 0 < d) (x : Ω) : residue d x < d := by
  cases d with
  | zero => omega
  | succ k => exact ZMod.val_lt (x.val k)

theorem residue_shift (d n : ℕ) (hd : 0 < d) (x : Ω) :
    residue d (n • step+x) = (n+residue d x)%d := by
  cases d with
  | zero => omega
  | succ k =>
    change (n • (1:ZMod (k+1)) + x.val k).val = (n+(x.val k).val)%(k+1)
    rw [nsmul_one,ZMod.val_add,ZMod.val_natCast,Nat.mod_add_mod]

end LambertDigits
