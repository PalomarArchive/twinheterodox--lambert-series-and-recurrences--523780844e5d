module

public import FormPrimes.Power.Neighbors
public import Mathlib.NumberTheory.Multiplicity

@[expose] public section
noncomputable section
namespace PowerClasses.Lines
open Finset
open scoped Classical

variable {p n D : ℕ} [Fact p.Prime] {a c : ℤ} {x : ZMod p}

theorem lift (ha : (a:ZMod p) ≠ 0) (hD : (D:ZMod p) ≠ 0)
    (hx : x ≠ 0) (hc : (a:ZMod p)*x^D+(c:ZMod p) = 0) (hn : 1 ≤ n) :
    ∃ u : ℕ, (u:ZMod p) = x ∧ (p:ℤ)^n ∣ a*(u:ℤ)^D+c := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨x.val,ZMod.natCast_zmod_val _,?_⟩
    rw [pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rwa [ZMod.natCast_zmod_val]
  | succ n hn ih =>
    obtain ⟨u,hu,z,hz⟩ := ih
    let d : ℤ := a*(u:ℤ)^(D-1)*D
    have hd : (d:ZMod p) ≠ 0 := by
      unfold d
      push_cast
      rw [hu]
      exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hx)) hD
    let y := -(z:ZMod p)/(d:ZMod p)
    let v := p^n*y.val
    have hv : (v:ℤ) = (p:ℤ)^n*y.val := by simp [v]
    have hy : (p:ℤ) ∣ z+d*y.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ hd,add_neg_cancel]
    refine ⟨u+v,?_,?_⟩
    · rw [Nat.cast_add,hu,add_eq_left]
      exact (ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_of_dvd_left
        (dvd_pow_self _ (by omega : n ≠ 0)) _)
    have he : (p:ℤ)^(n+1) ∣ (v:ℤ)^2 := by
      rw [hv,mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have h1 := he.trans (sq_dvd_add_pow_sub_sub (v:ℤ) (u:ℤ) D)
    have h2 := mul_dvd_mul_left ((p:ℤ)^n) hy
    rw [← pow_succ] at h2
    have h3 := dvd_add (dvd_mul_of_dvd_right h1 a) h2
    convert h3 using 1
    push_cast
    unfold d
    rw [hv]
    linear_combination hz

def signal (A u v D m j i e : ℕ) : ℤ :=
  (v:ℤ)^e*((A:ℤ)*u^D+j-m)+i-j

theorem residue {A u v m j i e : ℕ} :
    (signal A u v D m j i e : ZMod p) =
      place ((A:ZMod p)*(u:ZMod p)^D) (v:ZMod p) m j i e := by
  simp [signal,place]

theorem target {A m j i e : ℕ} {u v : ZMod p} (ha : (A:ZMod p) ≠ 0)
    (hd : (D:ZMod p) ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hz : place ((A:ZMod p)*u^D) v m j i e = 0) (hn : 2 ≤ n) :
    ∃ U : ℕ, (U:ZMod p) = u ∧
      (p:ℤ)^(n-1) ≡ signal A U v.val D m j i e [ZMOD (p:ℤ)^n] := by
  let a : ℤ := (v.val:ℤ)^e*A
  let c : ℤ := (v.val:ℤ)^e*((j:ℤ)-m)+i-j-(p:ℤ)^(n-1)
  have h1 : (a:ZMod p) ≠ 0 := by
    simp only [a,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact mul_ne_zero (pow_ne_zero _ hv) ha
  have h2 : (a:ZMod p)*u^D+(c:ZMod p) = 0 := by
    unfold a c
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_self,zero_pow (by omega : n-1 ≠ 0),sub_zero]
    unfold place at hz
    linear_combination hz
  obtain ⟨U,hU,h⟩ := lift h1 hd hu h2 (by omega : 1 ≤ n)
  refine ⟨U,hU,Int.modEq_iff_dvd.mpr ?_⟩
  convert h using 1
  unfold a c signal
  ring

end PowerClasses.Lines
