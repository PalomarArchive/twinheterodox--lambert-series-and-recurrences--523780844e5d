module

public import SignedPairs.Rows

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords PrimeWords.Screen
namespace Grid

variable {s K D L H : ℕ} (G : Grid s K D L H)

theorem origin_shift (k j) : G.A.shift k j ≡ k [MOD G.A.D.factorial] := by
  rw [G.A.shift_eq]
  exact (step_mod _ _ _).trans (by simpa using G.unit.mul_left k)

theorem origin_outer (h i) : G.shift h i ≡ h [MOD G.B.factorial] := by
  rw [G.eq_shift]
  exact (step_mod _ _ _).trans (by simpa using G.one.mul_right h)

theorem common (k i j) : G.rho k i j ≡ k [MOD G.A.D.factorial] :=
  ((G.origin_outer _ _).of_dvd
    (Nat.factorial_dvd_factorial (show G.A.D ≤ G.B by have := G.big;omega))).trans
    (G.origin_shift _ _)

variable {G} {n : ℕ} {x : Fin D → ℕ} {m : Fin D → Fin s → ℕ} {k : ℕ}

theorem recover {k' : ℕ} {i i' j j'} (hk : K < k) (ht : k ≤ H) (ht' : k' ≤ H)
    (he : G.rho k i j = G.rho k' i' j') : k = k' ∧ i = i' ∧ j = j' := by
  have hD := G.A.wide.trans_le (Nat.self_le_factorial _)
  have hm : k ≡ k' [MOD G.A.D.factorial] :=
    (G.common k i j).symm.trans (he.symm ▸ G.common k' i' j')
  have h := hm.eq_of_lt_of_lt (ht.trans_lt hD) (ht'.trans_lt hD)
  subst k'
  unfold rho at he
  have hc : G.A.shift k j ≡ G.A.shift k j' [MOD G.B.factorial] :=
    (G.origin_outer _ _).symm.trans (he.symm ▸ G.origin_outer _ _)
  have hb : G.A.topShift < G.B.factorial :=
    lt_of_lt_of_le (by have := G.big;omega) (Nat.self_le_factorial _)
  have hs := hc.eq_of_lt_of_lt ((G.A.shift_bound ht _).trans_lt hb)
    ((G.A.shift_bound ht _).trans_lt hb)
  rw [hs,G.eq_shift,G.eq_shift] at he
  have hi := G.window.late _ (G.above hk _) (G.A.shift_bound ht j')
    (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (Nat.add_left_cancel he))
  rw [G.A.shift_eq,G.A.shift_eq] at hs
  exact ⟨rfl,hi,G.A.r.late _ hk ht
    (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (Nat.add_left_cancel hs))⟩

theorem Rows.retained (w : G.Rows n x m) (hk : K < k) (ht : k ≤ H) (i j)
    {p : ℕ} (hp : p ∈ (m i j+k).primeFactors) : p ∉ G.stock := by
  have hp' := Nat.mem_primeFactors.mp hp
  have hk' : 0 < k := by omega
  intro hh
  rcases mem_union.mp hh with h|h
  · have he := (w.start i).read hk' ht j
    rw [G.A.empty hk ht] at he
    exact notMem_empty _ (he ▸ mem_inter.mpr ⟨hp,h⟩)
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp h
  have hl' := (Nat.mem_primeFactors.mp hl).2.1
  let t := G.A.shift k j
  have ht' : t ≤ G.A.topShift := G.A.shift_bound ht _
  have hd : p ∣ x i + t := by
    unfold t
    rw [(w.start i).eval]
    exact dvd_mul_of_dvd_right hp'.2.1 _
  have h₁ : p ∣ n+G.shift t i := by rw [w.eval];exact dvd_mul_of_dvd_right hd _
  have h₂ : p ∣ n+G.shift t l := by rw [w.eval];exact dvd_mul_of_dvd_left hl' _
  rw [G.eq_shift] at h₁ h₂
  have hm := (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  have hb := G.high l p hl
  have co := hp'.1.coprime_iff_not_dvd.mpr (mt hp'.1.dvd_factorial.mp hb.not_ge)
  have hy := Nat.ModEq.cancel_left_of_coprime co ((hm.add_left_cancel' _).add_left_cancel' _)
  have eq : i = l := G.window.late t (G.above hk _) ht'
    (hy.eq_of_lt_of_lt ((G.fit _ ht' _).trans hb) ((G.fit _ ht' _).trans hb))
  subst l
  exact hp'.1.coprime_iff_not_dvd.mp
    ((w.secondFree (G.A.shift_pos k hk' j) ht' i).of_dvd hl' (dvd_refl _)) hd

end Grid

end SignedPairs
