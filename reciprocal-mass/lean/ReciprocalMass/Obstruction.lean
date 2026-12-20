module

public import ReciprocalMass.Realize

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Filter Scale
open scoped Classical Topology

variable {a : ℕ → ℤ} {r : Record a} {t K δ ε : ℝ} {b F m : ℕ}

theorem impossible (B : Conditions r t K δ) (hm : 0 < m) (hP : 6*m < r.P) (hmJ : m ≤ B.J)
    (hb : 2 ≤ b) (ha : ∀ e, |a e| ≤ F) (hw : AllWhole b (contribution a))
    (he : 0 < ε) (hδ : 40*F*r.size*δ*totalKernel < ε/2)
    (gap : ∀ d e : ℕ → ℕ, Matched r m B.J d e →
      close a b d B.J ε → close a b e B.J ε → False)
    (hS : mass (support a) (radius t) ≤ B.P)
    (hR : restricted (support a) K (radius t) ≤ B.R) : False := by
  have hU := B.local_mass.trans hR
  obtain ⟨i,hg,h₁,h₂⟩ := r.good_cost hP (wheel_pos B.D) B.U
    (hm.trans_le hmJ) B.horizon B.pos hU
  obtain ⟨site,hs⟩ := r.tracks_second hP i (wheel_pos B.D)
  have hf : B.FitsList (r.first m) (r.t-m) := by
    refine ⟨r.tracks_first _ _,r.first_pos hP,fun j _ => r.first_bound m j,?_,h₁.trans B.cost⟩
    intro j hj p _ hd
    exact (Nat.le_of_dvd (r.first_pos hP j) hd).trans (by
      unfold Record.first
      have := B.safe
      omega)
  have hl : B.FitsList (r.second m i) site :=
    ⟨hs,r.second_pos hP i,fun _ hj => r.second_bound hP hg hj,
      fun _ hj => r.second_primes hP i ((Nat.add_le_add_left hj _).trans B.safe),h₂.trans B.cost⟩
  have hg' : r.Good i B.J := fun s hs' => hg s (hs'.trans B.horizon)
  exact gap _ _ (r.matched hP hg')
    (Conditions.close_of_list hf hb ha hw he hδ hS hU)
    (Conditions.close_of_list hl hb ha hw he hδ hS hU)

theorem tolerance (he : 0 < ε) (F N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ 40*F*N*δ*totalKernel < ε/2 := by
  let C := 40*(F:ℝ)*N*totalKernel
  have hc : 0 ≤ C := by have := totalKernel_nn; unfold C; positivity
  let δ := ε/2/(C+1)
  have hp : 0 < δ := by unfold δ; positivity
  have hv : δ*(C+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,hp,?_⟩
  rw [← hv]
  unfold C
  linarith

theorem obstruct (hb : 2 ≤ b) (ha : Bounded a) (hu : Unbounded (support a))
    (hw : AllWhole b (contribution a)) (k : ℕ) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ᶠ x : ℝ in atTop, mass (support a) x ≤ T x^k →
      η*T x/log (T x) ≤ restricted (support a) K x := by
  obtain ⟨m,r,ε,hm,hP,he,hgap⟩ := separate hb ha hu
  obtain ⟨F,hF⟩ := ha
  obtain ⟨δ,hd,hδ⟩ := tolerance he F r.size
  obtain ⟨K,η,hK,hη,hB⟩ := realize r hd k m
  refine ⟨K,η,hK,hη,?_⟩
  filter_upwards [large_T.eventually hB,eventually_gt_atTop 1] with x hx h₁
  obtain ⟨B,hmJ,hp,hr⟩ := hx
  have heq : radius (T x) = x := by
    rw [radius,T,exp_log (log_pos h₁),exp_log (by linarith)]
  intro hS
  apply le_of_not_gt
  intro hl
  apply impossible B hm hP hmJ hb hF hw he hδ (hgap _ hmJ)
  · rwa [heq,hp]
  · rw [heq,hr]
    exact hl.le

end ReciprocalMass.Sieve
