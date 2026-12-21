module

public import FormPrimes.LiftRoot

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

open PowerClasses

theorem avoid_forms {k M : ℕ} (hk : Squarefree k) (hM : 0 < M) (s : Finset ℕ)
    (hs : ∀ l ∈ s, Squarefree l ∧ k ≠ l) :
    ∃ B a : ℕ, 0 < B ∧ ∀ x : ℕ, x ≡ a [MOD B] →
      x ≡ 1 [MOD M] ∧ ∀ l ∈ s, represented l (x^2+k*M^2) = false := by
  induction s using Finset.induction_on with
  | empty => exact ⟨M,1,hM,by simp⟩
  | @insert l s _ ih =>
    obtain ⟨B,a,hB,ha⟩ := ih (fun t ht => hs t (mem_insert_of_mem ht))
    obtain ⟨hl,hne⟩ := hs l (mem_insert_self _ _)
    obtain ⟨p,hp,hpr,hk',hl'⟩ := separate_prime hk hl hne (2+k+M+B)
    have hb : Nat.Coprime p B := Nat.coprime_of_lt_prime hB.ne' (by omega) hpr
    obtain ⟨t,ht,ht'⟩ := pick_root hpr (by omega) (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero hk.ne_zero) (by omega)) (Nat.not_dvd_of_pos_of_lt hM (by omega)) hk'
    obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder (hb.pow_left 2) t a
    refine ⟨p^2*B,u,Nat.mul_pos (pow_pos hpr.pos _) hB,?_⟩
    intro x hx
    obtain ⟨hm,he⟩ := ha x ((hx.of_dvd (dvd_mul_left _ _)).trans hv)
    have hx' : x^2 + k*M^2 ≡ t^2 + k*M^2 [MOD p^2] :=
      (((hx.of_dvd (dvd_mul_right _ _)).trans hu).pow 2).add_right _
    refine ⟨hm,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact exclude hpr hl' ((hx'.dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr ht)
        (fun h => ht' ((hx'.dvd_iff (dvd_refl _)).mp h))
    exact he _ hj

theorem squarefree_isolate : Isolate Squarefree represented := by
  intro s hs k hk M hM
  have hk' := hs k hk
  obtain ⟨B,x,_,h⟩ := avoid_forms hk' hM (s.erase k) (fun l hl =>
    ⟨hs l (mem_erase.mp hl).2,Ne.symm (mem_erase.mp hl).1⟩)
  obtain ⟨hx,he⟩ := h x (Nat.ModEq.refl _)
  have hkpos := Nat.pos_of_ne_zero hk'.ne_zero
  refine ⟨x^2+k*M^2,by positivity,?_,?_,fun l hl hn => he _ (mem_erase.mpr ⟨hn,hl⟩)⟩
  · apply Nat.Coprime.symm
    apply transports _ (Nat.coprime_one_left _)
    have hd : M ∣ k*M^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
    simpa using (hx.pow 2).add hd.modEq_zero_nat
  · simp only [represented,decide_eq_true_eq]
    exact ⟨x,M,by push_cast; rfl⟩

theorem squarefree_independence {F : Filter ℕ} {b : ℕ} {C : ℝ} (H : LargeSieve C)
    (hC : 1 ≤ C) (h : ChebSplit F) (hc : Cyclotomic F) (hr : NarrowRay F) (hb : 2 ≤ b) :
    Independent b Squarefree represented :=
  independent H hC h hc hr hb (fun k _ => selected_norm k) squarefree_isolate

end FormPrimes
