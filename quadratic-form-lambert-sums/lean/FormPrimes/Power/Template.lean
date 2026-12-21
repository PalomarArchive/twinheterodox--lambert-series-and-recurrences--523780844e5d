module

public import FormPrimes.Power.LocalFactor

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular
open PowerClasses.Modular.Frame

structure Template (A : Rules) (S : Finset ℕ) where
  L : Frame S
  w : L.I → ℂ
  mean : w L.main = vol A S
  small : ∀ i, ‖w i‖ ≤ vol A S

structure Bounds {A : Rules} {S : Finset ℕ} (F : Template A S) (R ε : ℝ) where
  u : ℕ → ℝ
  l : ℕ → ℝ
  x : F.L.I → ℂ
  y : F.L.I → ℂ
  high : ∀ n, allow A S n ≤ u n
  low : ∀ n, l n ≤ allow A S n
  upper : F.L.Shows u x R
  lower : F.L.Shows l y R
  above : ∀ i, ‖x i-F.w i‖ ≤ ε
  below : ∀ i, ‖y i-F.w i‖ ≤ ε

variable {A : Rules} {S T : Finset ℕ} {F : Template A S} {R V ε δ : ℝ} {p : ℕ}

theorem Bounds.relax (H : Bounds F R ε) (hr : R ≤ V) (he : ε ≤ δ) :
    Nonempty (Bounds F V δ) :=
  ⟨⟨H.u,H.l,H.x,H.y,H.high,H.low,H.upper.relax hr,H.lower.relax hr,
    fun i => (H.above i).trans he,fun i => (H.below i).trans he⟩⟩

def bare (A : Rules) : Template A ∅ where
  L := Frame.base
  w := Frame.base.spike
  mean := by simp [Frame.spike,vol]
  small := by intro i; unfold Frame.spike; split <;> simp [vol]

theorem blank (A : Rules) (hr : 1 ≤ R) (he : 0 ≤ ε) :
    Nonempty (Bounds (bare A) R ε) := by
  refine ⟨⟨1,1,Frame.base.spike,Frame.base.spike,?_,?_,Frame.base.const hr,Frame.base.const hr,
    ?_,?_⟩⟩ <;> simp [allow,bare,he]

theorem crude (F : Template A S) (h : Fit A S) : Nonempty (Bounds F 1 (bulk A S)) := by
  have he := h.vol_le.trans (one_bulk A S)
  refine ⟨⟨1,0,F.L.spike,0,?_,fun _ => mark_nn _,F.L.const le_rfl,F.L.zero _,?_,?_⟩⟩
  · intro n
    simp only [allow,mark,Pi.one_apply]
    split <;> norm_num
  · intro i
    by_cases hi : i = F.L.main
    · subst i
      rw [spike,ite_eq_left rfl,F.mean,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h.vol_le)]
      exact (sub_le_self _ h.vol_pos.le).trans (one_bulk A S)
    simpa [spike,hi] using (F.small i).trans he
  · intro i
    simpa using (F.small i).trans he

variable (H : LocalFactor A p) (G : Template A S)
  (h : Disjoint {p} S) (d : (packet {p}).Coprime (packet S))

include h in
theorem vol_add : vol A ({p} ∪ S) = (1-rate A p)*vol A S := by
  unfold vol; rw [prod_union h,prod_singleton]

def attach (hf : Fit A {p}) : Template A ({p} ∪ S) where
  L := H.L.pair G.L h d
  w := cross (H.L.spike-H.c) G.w
  mean := by
    change (H.L.spike H.L.main-H.c H.L.main)*G.w G.L.main = _
    rw [spike,ite_eq_left rfl,H.mean,G.mean,vol_add h]
    push_cast
    rfl
  small := by
    rintro ⟨i,j⟩
    change ‖(H.L.spike i-H.c i)*G.w j‖ ≤ _
    rw [norm_mul,vol_add h]
    refine mul_le_mul ?_ (G.small j) (norm_nonneg _) (by linarith [hf.rate_le (mem_singleton_self p)])
    by_cases hi : i = H.L.main
    · subst i
      rw [spike,ite_eq_left rfl,H.mean,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_of_nonneg (by linarith [hf.rate_le (mem_singleton_self p)])]
    rw [spike,ite_eq_right hi,zero_sub,norm_neg]
    exact (H.small i).trans (by linarith [hf.rate_le (mem_singleton_self p)])

end Modular

end PowerClasses
