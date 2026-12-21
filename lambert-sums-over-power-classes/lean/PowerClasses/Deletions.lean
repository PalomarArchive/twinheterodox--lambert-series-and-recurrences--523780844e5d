module

public import PowerClasses.Perfect

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Filter
open scoped Classical

def OffRay (B : ℕ → Bool) :=
  ∀ n : ℕ, 0 < n → (∀ i : ℕ, n ≠ 2^i) → B n = true

def Repeats (B : ℕ → Bool) :=
  {i : ℕ | B (2^i) = false}.Infinite ∧ {i : ℕ | B (2^i) = true}.Infinite

variable {b : ℕ} {B : ℕ → Bool}

theorem OffRay.rest (h : OffRay B) : Restricted (powers 1) B {1} := by
  intro t ht he i
  have hp : 0 < t := Nat.pos_of_ne_zero (by rintro rfl;simp at ht)
  have hn : t ≠ 1 := fun e => he (mem_singleton.mpr e)
  rw [h _ (by positivity)]
  · simp [powers]
  intro j hh
  have hd : t ∣ 2^j := hh ▸ dvd_mul_left ..
  exact hn (((Nat.coprime_two_right.mpr ht).pow_right j).eq_one_of_dvd hd)

theorem both_values (h : OffRay B) : Changing B 1 ↔ Repeats B := by
  have hv (n : ℕ) (hn : B (2^1*n) ≠ B n) :
      ∃ i : ℕ, n = 2^i ∧ B (2^(i+1)) ≠ B (2^i) := by
    have hp : n ≠ 0 := fun e => hn (by simp [e])
    obtain ⟨i,t,ht,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hp
    by_cases he : t = 1
    · subst t;exact ⟨i,mul_one _,by simpa [pow_succ'] using hn⟩
    have hh := h.rest t ht (by simp [he])
    apply False.elim
    apply hn
    rw [← mul_assoc,← pow_add,hh,hh]
    simp [powers]
  constructor
  · intro hc
    have hi (u : Bool) : {i : ℕ | B (2^i) = u}.Infinite := by
      intro hf
      obtain ⟨N,hN⟩ := hf.bddAbove
      apply hc
      refine ((finite_toSet (range (N+1))).image (fun j => 2^j)).subset ?_
      intro n hn
      obtain ⟨i,rfl,he⟩ := hv n hn
      have he' : B (2^(i+1)) = u ∨ B (2^i) = u := by cases u <;> grind
      exact ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr (he'.elim
        (fun h' => (Nat.le_succ i).trans (hN h')) (fun h' => hN h'))),rfl⟩
    exact ⟨hi false,hi true⟩
  intro hc hf
  obtain ⟨N,hN⟩ := hf.bddAbove
  have he (k : ℕ) : B (2^(N+k)) = B (2^N) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have ht : B (2^1*2^(N+k)) = B (2^(N+k)) := by
        by_contra hm
        have hh := hN hm
        have hl : N+k < 2^(N+k) := Nat.lt_two_pow_self
        omega
      rw [← add_assoc,pow_succ',← ih]
      simpa using ht
  have hi : {i : ℕ | B (2^i) = !B (2^N)}.Infinite := by
    cases h : B (2^N)
    · exact hc.2
    exact hc.1
  obtain ⟨k,hk,hk'⟩ := hi.exists_gt N
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk'.le
  exact (Bool.not_eq_self _).mp ((show B (2^(N+l)) = !B (2^N) from hk).symm.trans (he l))

theorem deleted (hb : 2 ≤ b) (hq : searchFor b 1) (h : OffRay B) :
    Joint b B ↔ Repeats B :=
  (restricted_iff hb one_pos hq (powers_classes one_pos) (powers_mask one_pos) h.rest).trans
    (both_values h)

end PowerClasses
