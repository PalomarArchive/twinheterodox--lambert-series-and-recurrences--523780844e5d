module

public import SignedPairs.Families
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset


/-- The first flag imposes the class 1 mod 4. The second selects the squares. -/
def qr (restrict square : Bool) : Set ℕ :=
  {n | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ n = p*q ∧
      (restrict = true → p % 4 = 1 ∧ q % 4 = 1) ∧ (IsSquare (p : ZMod q) ↔ square = true)}

theorem qr_unbounded (u s : Bool) : (qr u s).Infinite := by
  let a : ℕ := if s then 9 else 13
  have hc : a.Coprime 20 := by unfold a;split <;> decide
  have hsq : IsSquare (a : ZMod 5) ↔ s = true := by
    rw [isSquare_iff_exists_sq]
    cases s <;> decide
  have ha : a % 4 = 1 := by unfold a;split <;> decide
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨q,⟨hq,hqa⟩,hn⟩ :=
    (Nat.infinite_setOfPred_prime_and_modEq (by decide : 20 ≠ 0) hc).exists_gt (n+5)
  have hq4 : q % 4 = 1 := (show q % 4 = a % 4 from hqa.of_dvd (by decide)).trans ha
  have hq5 := (ZMod.natCast_eq_natCast_iff q a 5).mpr (hqa.of_dvd (by decide))
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨5*q,⟨5,q,by decide,hq,by decide,by omega,rfl,
    fun _ => ⟨rfl,hq4⟩,?_⟩,by omega⟩
  rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=q) rfl (by omega),hq5]
  exact hsq

theorem ordered_unique {p q r t : ℕ} (hp : p.Prime) (_hq : q.Prime) (hr : r.Prime)
    (ht : t.Prime) (hpq : p < q) (hrt : r < t) (he : p*q = r*t) : p = r ∧ q = t := by
  have l : p ∣ r*t := he ▸ dvd_mul_right _ _
  rcases hp.dvd_mul.mp l with hl|hl
  · have e := (Nat.prime_dvd_prime_iff_eq hp hr).mp hl
    subst r
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hp.pos he⟩
  have e := (Nat.prime_dvd_prime_iff_eq hp ht).mp hl
  subst t
  rw [mul_comm r] at he
  have := Nat.eq_of_mul_eq_mul_left hp.pos he
  omega

theorem qr_separate (u : Bool) {s t : Bool} (hn : s ≠ t) :
    qr u s ∩ qr u t = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro n ⟨⟨p,q,hp,hq,_,hpq,he,_,hs⟩,⟨r,k,hr,hk,_,hrk,he',_,ht⟩⟩
  obtain ⟨rfl,rfl⟩ := ordered_unique hp hq hr hk hpq hrk (he.symm.trans he')
  exact hn (Bool.eq_iff_iff.mpr (hs.symm.trans ht))

/-- Corollary 3. Both residue-class choices work in every integer base. -/
theorem qr_independent {b : ℕ} (hb : 2 ≤ b) (u : Bool) :
    LinearIndependent ℚ (fun o : Option Bool => o.casesOn' (1:ℝ)
      (fun s => series b (qr u s))) := by
  refine almost_disjoint hb (qr u) ?_ (qr_unbounded u) ?_
  · rintro _ _ ⟨p,q,hp,hq,_,_,e,_⟩
    exact Or.inr ⟨p,q,hp,hq,e⟩
  intro i j h
  rw [qr_separate u h]
  exact Set.finite_empty

end SignedPairs
