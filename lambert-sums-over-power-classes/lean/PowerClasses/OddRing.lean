module

public import PowerClasses.Positive
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section
noncomputable section
namespace PowerClasses
open Filter Finset Polynomial
open scoped Classical

abbrev RingOfFunctions := ArithmeticFunction ℂ

namespace Layers
abbrev R := RingOfFunctions

private theorem leading (u : R) (hu : u ≠ 0) :
    ∃ n, 0 < n ∧ u n ≠ 0 ∧ ∀ i, u i ≠ 0 → n ≤ i := by
  have hex : ∃ n, u n ≠ 0 := by
    by_contra! h
    exact hu (ArithmeticFunction.ext h)
  have hn := Nat.find_spec hex
  exact ⟨Nat.find hex,Nat.pos_of_ne_zero fun h => hn (by rw [h];simp),hn,
    fun i hi => Nat.find_min' hex hi⟩

scoped instance : NoZeroDivisors R := by
  constructor
  intro u v h
  by_contra! hh
  obtain ⟨i,hi,hu,hm⟩ := leading u hh.1
  obtain ⟨j,hj,hv,hn⟩ := leading v hh.2
  have hp : i*j ≠ 0 := (Nat.mul_pos hi hj).ne'
  have he : (u*v) (i*j) = 0 := by rw [h];rfl
  rw [ArithmeticFunction.mul_apply,sum_eq_single_of_mem (i,j)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp⟩)] at he
  · exact mul_ne_zero hu hv he
  rintro ⟨a,b⟩ hab hne
  by_cases ha : u a = 0
  · exact mul_eq_zero_of_left ha _
  by_cases hb : v b = 0
  · exact mul_eq_zero_of_right _ hb
  have he' : a*b = i*j := (Nat.mem_divisorsAntidiagonal.mp hab).1
  have hle := hm _ ha
  have hle' := hn _ hb
  have heq : i = a := by
    by_contra h'
    exact (lt_irrefl (i*j)) ((Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hle h') hj).trans_le
      ((Nat.mul_le_mul_left a hle').trans_eq he'))
  subst a
  exact (hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hi he'))).elim

scoped instance : Nontrivial R :=
  ⟨1,0,fun he => by
    have h := congrArg (fun f : R => f 1) he
    simp at h⟩

scoped instance : IsDomain R := NoZeroDivisors.to_isDomain _

def layer (a : ℕ → ℤ) (i : ℕ) : R :=
  ⟨fun n => if Odd n then (a (2^i*n):ℂ) else 0,by simp⟩

def mass (j : ℕ) (c : ℤ) : R :=
  ⟨fun n => if n = j ∧ Odd n then (c:ℂ) else 0,by simp⟩

variable {a g : ℕ → ℤ} {n i j : ℕ} {c : ℤ}

theorem layer_apply (a : ℕ → ℤ) (i n : ℕ) :
    layer a i n = if Odd n then (a (2^i*n):ℂ) else 0 := rfl

theorem at_odd (hn : Odd n) : layer a i n = (a (2^i*n) : ℂ) :=
  ite_eq_left hn

theorem at_even (hn : ¬Odd n) : layer a i n = 0 :=
  ite_eq_right hn

theorem on_mass (j : ℕ) (c : ℤ) (n : ℕ) :
    mass j c n = if n = j ∧ Odd n then (c:ℂ) else 0 := rfl

theorem mass_mul (hj : Odd j) (u : R) (n : ℕ) :
    (mass j c * u) n = if j ∣ n then (c:ℂ)*u (n/j) else 0 := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => mass j c x * u y)]
  by_cases hn : n = 0
  · simp [hn]
  by_cases hd : j ∣ n
  · rw [sum_eq_single_of_mem j (Nat.mem_divisors.mpr ⟨hd,hn⟩) fun k _ h => by
      simp [on_mass,h]]
    simp [on_mass,hj,hd]
  rw [ite_eq_right hd]
  exact sum_eq_zero fun k hk => by
    have hkj : k ≠ j := fun e => hd (e ▸ (Nat.mem_divisors.mp hk).1)
    simp [on_mass,hkj]

theorem odd_dilate (hj : Odd j) (c : ℤ) (a : ℕ → ℤ) (i : ℕ) :
    layer (fun n => c*dil j a n) i = mass j c * layer a i := by
  ext n
  rw [mass_mul hj]
  have hco : j.Coprime (2^i) := (Nat.coprime_two_right.mpr hj).pow_right _
  by_cases hd : j ∣ n
  · have eq : Odd n ↔ Odd (n/j) := by
      have he := Nat.odd_mul (m:=j) (n:=n/j)
      rwa [Nat.mul_div_cancel' hd,and_iff_right hj] at he
    simp only [layer_apply,dil,hco.dvd_mul_left,hd,ite_true,Nat.mul_div_assoc _ hd,
      eq,Int.cast_mul,mul_ite,mul_zero]
  simp [layer_apply,dil,hco.dvd_mul_left,hd]

theorem add_layer (a g : ℕ → ℤ) (i : ℕ) :
    layer (fun n => a n + g n) i = layer a i + layer g i := by
  ext n
  rw [add_apply]; by_cases h : Odd n <;> simp [layer_apply,h]

theorem sub_layer (a g : ℕ → ℤ) (i : ℕ) :
    layer (fun n => a n - g n) i = layer a i - layer g i := by
  ext n
  change _ = layer a i n - layer g i n; by_cases h : Odd n <;> simp [layer_apply,h]

end Layers
end PowerClasses
