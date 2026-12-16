module

public import SignedPairs.Compare

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset


theorem separate_rows {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp' : p % 4 = 1) (hr' : r % 4 = 1) (hpr : p ≠ r) (N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ N < q ∧ p < q ∧ r < q ∧
      signs (p*q) = 1 ∧ signs (r*q) = -1 := by
  have pp := hp.two_le
  have rr := hr.two_le
  have hp2 : 2 < p := by omega
  have hr2 : 2 < r := by omega
  have c4 : Nat.Coprime 4 r :=
    ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.ne).pow_left 2
  have cp := c4.mul_left ((Nat.coprime_primes hp hr).mpr hpr)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' (F:=ZMod r)
    (by rw [ZMod.ringChar_zmod_n];omega)
  obtain ⟨m,hm,hm'⟩ := Nat.chineseRemainder cp 1 (u:ZMod r).val
  have cop : m.Coprime (4*p*r) := by
    apply Nat.Coprime.mul_right
    · rw [← ZMod.isUnit_iff_coprime,(ZMod.natCast_eq_natCast_iff ..).mpr hm]
      simp
    rw [← ZMod.isUnit_iff_coprime,(ZMod.natCast_eq_natCast_iff ..).mpr hm',
      ZMod.natCast_zmod_val]
    exact u.isUnit
  obtain ⟨q,⟨hq,hqm⟩,hN⟩ :=
    (Nat.infinite_setOfPred_prime_and_modEq (by positivity) cop).exists_gt (N+p+r)
  have h := (hqm.of_dvd (dvd_mul_right ..)).trans hm
  have hp1 := (ZMod.natCast_eq_natCast_iff q 1 p).mpr (h.of_dvd (dvd_mul_left ..))
  have hr1 := (ZMod.natCast_eq_natCast_iff q _ r).mpr
    ((hqm.of_dvd (dvd_mul_left ..)).trans hm')
  have h4 : q % 4 = 1 := h.of_dvd (dvd_mul_right ..)
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨q,hq,h4,by omega,by omega,by omega,?_,?_⟩
  · rw [sign_pair hp hq hp2 (by omega),ite_eq_left]
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp' (by omega),hp1,Nat.cast_one]
    exact IsSquare.one
  rw [sign_pair hr hq hr2 (by omega),ite_eq_right]
  rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hr' (by omega),
    hr1,ZMod.natCast_zmod_val]
  exact quadraticChar_neg_one_iff_not_isSquare.mp hu

/-- No finite ordered color rule can agree even up to finitely many
exceptions in each fixed row. -/
theorem no_colors {α : Type} [Finite α] (color : ℕ → α) (w : α → α → ℤ) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧
      {q : ℕ | q.Prime ∧ q % 4 = 1 ∧ p < q ∧ signs (p*q) ≠ w (color p) (color q)}.Infinite := by
  have inf : {p : ℕ | p.Prime ∧ p % 4 = 1}.Infinite :=
    Nat.infinite_setOfPred_prime_and_modEq (by decide : 4 ≠ 0) (by decide : Nat.Coprime 1 4)
  obtain ⟨_,_,hc⟩ := infinite_class inf (Set.finite_univ (α:=α)) color
    (fun _ _ => Set.mem_univ _)
  obtain ⟨p,⟨hp,hp'⟩,hpc⟩ := hc.nonempty
  obtain ⟨r,⟨⟨hr,hr'⟩,hrc⟩,hpr⟩ := hc.exists_gt p
  by_contra! h
  obtain ⟨A,hA⟩ := (h p hp hp').exists_le
  obtain ⟨B,hB⟩ := (h r hr hr').exists_le
  obtain ⟨q,hq,hq',hN,hpq,hrq,hs,ht⟩ := separate_rows hp hr hp' hr' hpr.ne (A+B)
  have a : signs (p*q) = w (color p) (color q) := by
    by_contra hh
    have := hA q ⟨hq,hq',hpq,hh⟩
    omega
  have b : signs (r*q) = w (color r) (color q) := by
    by_contra hh
    have := hB q ⟨hq,hq',hrq,hh⟩
    omega
  rw [hpc] at a
  rw [hrc] at b
  omega

end SignedPairs
