module

public import FormPrimes.Power.ChooseV
public import Mathlib.RingTheory.ZMod.UnitsCyclic

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace UnitsPower
variable {D m n : ℕ}

abbrev kernel (D : ℕ) (G : Type) [CommGroup G] := (powMonoidHom (α:=G) D).ker

theorem index_two {G : Type} [CommGroup G] [Finite G]
    (hD : 0 < D) (g : G) (hg : Nat.card G ≤ 2 * orderOf g) :
    Nat.card (kernel D G) ≤ 2*D := by
  let f : G →* G := powMonoidHom D
  let v : f.range := ⟨f g,g,rfl⟩
  have ht := congrArg (fun a : f.range => (a:G)) (pow_card_eq_one' (x:=v))
  have hp : 0 < Nat.card f.range := Nat.card_pos
  have he : orderOf g ∣ D * Nat.card f.range := by
    rw [orderOf_dvd_iff_pow_eq_one,pow_mul]
    exact ht
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [show kernel D G = f.ker from rfl,Subgroup.card_ker_mul_card_range,mul_assoc]
  exact hg.trans (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by positivity) he))

theorem prime_power (hD : 0 < D) (p : ℕ) (hp : p.Prime) (n : ℕ) :
    Nat.card (kernel D (ZMod (p^n))ˣ) ≤ 2*D := by
  have : NeZero (p^n) := ⟨(pow_pos hp.pos _).ne'⟩
  by_cases h : p = 2
  · subst p
    apply index_two hD ZMod.unitFive
    rw [ZMod.orderOf_unitFive,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    match n with
    | 0 => norm_num
    | 1 => norm_num [Nat.totient_prime Nat.prime_two]
    | n+2 =>
      rw [Nat.totient_prime_pow_succ Nat.prime_two,Nat.add_sub_cancel_right,pow_succ]
      simp; omega
  have := ZMod.isCyclic_units_of_prime_pow p hp h n
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod (p^n))ˣ)
  exact index_two hD g (by rw [hg]; omega)

theorem pair {G H K : Type} [CommGroup G] [CommGroup H] [CommGroup K]
    [Finite H] [Finite K] (e : G ≃* H × K) (D : ℕ) :
    Nat.card (kernel D G) ≤ Nat.card (kernel D H) * Nat.card (kernel D K) := by
  have ht (x : kernel D G) : (e x.val)^D = 1 := by
    rw [← map_pow,show x.val ^ D = 1 from x.property,map_one]
  let f := fun x : kernel D G =>
    ((⟨(e x.val).1,congrArg Prod.fst (ht x)⟩ : kernel D H),
     (⟨(e x.val).2,congrArg Prod.snd (ht x)⟩ : kernel D K))
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective f (fun x y h => Subtype.ext (e.injective ?_))
  exact Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)

theorem bound (hD : 0 < D) (hn : 0 < n) :
    Nat.card (kernel D (ZMod n)ˣ) ≤ (2*D)^n.primeFactors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => rw [Nat.card_unique]; simp
  | prime_pow p n hp h =>
    rw [Nat.primeFactors_prime_pow h.ne' hp,card_singleton,pow_one]
    exact prime_power hD p hp n
  | coprime a b ha hb h ih jh =>
    have h1 : 0 < a := by omega
    have h2 : 0 < b := by omega
    have : NeZero a := ⟨h1.ne'⟩
    have : NeZero b := ⟨h2.ne'⟩
    let e := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
    rw [Nat.primeFactors_mul h1.ne' h2.ne',card_union_of_disjoint h.disjoint_primeFactors,pow_add]
    exact (pair e D).trans (Nat.mul_le_mul (ih h1) (jh h2))

end UnitsPower

end PowerClasses
