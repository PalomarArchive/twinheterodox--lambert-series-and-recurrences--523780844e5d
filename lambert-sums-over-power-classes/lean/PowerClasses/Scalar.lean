module

public import PowerClasses.Identity

@[expose] public section
noncomputable section
namespace PowerClasses.Layers
open Finset Polynomial
open scoped Classical
scoped instance : CharZero R := by
  constructor;intro m n he
  exact Nat.cast_injective ((algebraMap ℂ R).injective (by simpa using he))

abbrev ι := algebraMap ℂ R

private theorem factors (m : Multiset ℂ) (z : ℂ) (a : R) (P Q : R[X])
    (h : P*Q = C a * (C z * (m.map (X - C ·)).prod).map ι)
    (h0 : P*Q ≠ 0) :
    ∃ u : R, ∃ U : ℂ[X], P = C u * U.map ι ∧ U ∣ C z * (m.map (X - C ·)).prod := by
  induction m using Multiset.induction_on generalizing P Q with
  | empty =>
    have ht := congrArg natDegree h
    obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp h0
    rw [natDegree_mul hp hq] at ht
    simp only [Multiset.map_zero,Multiset.prod_zero,mul_one,map_C,← C_mul,natDegree_C] at ht
    refine ⟨P.coeff 0,1,?_,one_dvd _⟩
    simpa using eq_C_of_natDegree_eq_zero (p:=P) (by omega)
  | @cons x m ih =>
    let f : ℂ[X] := C z * (m.map (X - C ·)).prod
    have he : C z * ((x ::ₘ m).map (X - C ·)).prod = (X-C x)*f := by
      rw [Multiset.map_cons,Multiset.prod_cons];unfold f;ring
    rw [he] at h ⊢
    have ht : P*Q = (X-C (ι x)) * (C a * f.map ι) := by
      rw [h,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C];ring
    have hy : (X-C (ι x):R[X]) ≠ 0 := X_sub_C_ne_zero _
    have hz : C a * f.map ι ≠ 0 := (mul_ne_zero_iff.mp (ht ▸ h0 : (X-C (ι x)) * _ ≠ 0)).2
    have hh : P.IsRoot (ι x) ∨ Q.IsRoot (ι x) := by
      have hr := dvd_iff_isRoot.mp (show (X-C (ι x)) ∣ P*Q by rw [ht];exact dvd_mul_right _ _)
      rwa [IsRoot,eval_mul,mul_eq_zero] at hr
    rcases hh with hp|hq
    · obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr hp
      rw [hp,mul_assoc] at ht
      have ht' := mul_left_cancel₀ hy ht
      obtain ⟨u,U,hu,hd⟩ := ih p Q ht' (ht'.symm ▸ hz)
      refine ⟨u,(X-C x)*U,?_,mul_dvd_mul_left _ hd⟩
      rw [hp,hu,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C];ring
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hq
    rw [hq,mul_left_comm] at ht
    have ht' := mul_left_cancel₀ hy ht
    obtain ⟨u,U,hu,hd⟩ := ih P q ht' (ht'.symm ▸ hz)
    exact ⟨u,U,hu,dvd_mul_of_dvd_right hd _⟩

theorem scalar (a : R) (F : ℂ[X]) (P Q : R[X])
    (h : P*Q = C a * F.map ι) (h0 : P*Q ≠ 0) :
    ∃ u : R, ∃ U : ℂ[X], P = C u * U.map ι ∧ U ∣ F := by
  obtain ⟨m,hm⟩ := splits_iff_exists_multiset.mp (IsAlgClosed.splits F)
  rw [hm] at h ⊢
  exact factors m _ a P Q h h0

theorem scalar_at (u : R) (U : ℂ[X]) (i n : ℕ) :
    ((C u * U.map ι).coeff i) n = U.coeff i * u n := by
  rw [coeff_C_mul,coeff_map,mul_comm,← Algebra.smul_def]
  rfl

end PowerClasses.Layers
