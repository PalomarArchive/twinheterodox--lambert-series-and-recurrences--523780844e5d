module

public import FormPrimes.Power.Readout

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


variable {m n J H D t v i j e p : ℕ} {Z : ℝ} {P : Finset ℕ}

theorem shift_clear (hm : m ≤ J) (hj : j ≤ J) (hi : J < i) (hi' : i ≤ H)
    (hp : H < p) (hd : p ∣ v) :
    ¬(p:ℤ) ∣ location 0 v m j i e := by
  have hu (x : ℕ) (hx : x ≤ J) : ¬(p:ℤ) ∣ (i:ℤ)-x := by
    rw [← Nat.cast_sub (by omega : x ≤ i),Int.natCast_dvd_natCast]
    exact fun h => (Nat.le_of_dvd (by omega) h).not_gt (by omega)
  by_cases he : e = 0
  · rw [show location 0 v m j i e = (i:ℤ)-m by simp only [location,he,pow_zero];push_cast;ring]
    exact hu m hm
  rw [location,add_sub_assoc]
  have h := dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.mpr hd) he)
    ((0:ℕ)+ (j:ℤ)-m)
  rw [dvd_add_right h]
  exact hu j hj

theorem PrimeProduct.coprime (hv : PrimeProduct P v)
    (h : ∀ p ∈ P, ¬p ∣ n) : v.Coprime n :=
  Nat.coprime_of_dvd fun p pp hd => h _ (hv.2 p pp hd)

namespace Modular.Pattern

variable (A : Pattern D m n J H t v)

theorem content (hm : m ≤ J) (hZ : H < Z)
    (hp : P ⊆ window Z) (hv : PrimeProduct P v)
    (hc : ∀ s, PrimeProduct P (A.coef s))
    (hclear : ∀ s, ∀ p ∈ P, p ∣ A.coef s → clearAt m J (n*J) H v p)
    {x : Index} (hx : x ∈ indices J n) (hi : J < i) (hi' : i ≤ H) :
    (A.row x i).content ∣ t := by
  have h1 := (idx.mp hx).1
  have h2 := (idx.mp hx).2
  let c := (A.row x i).constant.natAbs
  have hs : (A.coef x.1).Coprime c := by
    apply Nat.coprime_of_dvd
    intro p pp hd
    exact fun hh => hclear x.1 p ((hc _).2 p pp hd) hd _ _ _ h1 h2 hi hi'
      (Int.natCast_dvd.mpr hh)
  have ht : v.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p pp hd
    have hH : H < p := by exact_mod_cast hZ.trans_le (inWindow (hp (hv.2 p pp hd))).2.1
    exact fun hh => shift_clear hm h1 hi hi' hH hd (Int.natCast_dvd.mpr hh)
  have h : (A.coef x.1*v^x.2.2).Coprime c :=
    Nat.coprime_mul_iff_left.mpr ⟨hs,ht.pow_left _⟩
  have hu : (A.row x i).content.Coprime (A.coef x.1*v^x.2.2) :=
    h.symm.of_dvd_left (Nat.gcd_dvd_right ..)
  exact hu.dvd_of_dvd_mul_right (A.row x i).content_dvd

end Modular.Pattern

end PowerClasses
