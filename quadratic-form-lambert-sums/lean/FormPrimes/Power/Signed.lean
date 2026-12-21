module

public import FormPrimes.Power.Colors

@[expose] public section
noncomputable section
namespace PowerClasses
open Filter Finset
open scoped Classical

def dil (j : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ := if j ∣ n then a (n/j) else 0

def odds (A : ℕ → Bool) (n : ℕ) : ℤ := if Odd n then digit A n else 0

def reflect (A : ℕ → Bool) (n : ℕ) : ℤ :=
  digit A n + (-2)*odds A n + 2*dil 2 (odds A) n

def plus (b : ℕ) (A : ℕ → Bool) (j : ℕ) := L ((b:ℝ)^j) A

def minus (b : ℕ) (A : ℕ → Bool) (j : ℕ) := L ((-(b:ℝ))^j) A

variable {b r j : ℕ} {a g : ℕ → ℤ} {A B : ℕ → Bool} {v : ℝ}

theorem Series.dilate (h : Series (b^j) a v) (hj : 0 < j) :
    Series b (dil j a) v := by
  obtain ⟨M,hM⟩ := h.1
  refine ⟨⟨M,fun n => ?_⟩,?_⟩
  · unfold dil;split
    · exact hM _
    simp
  have hi : Function.Injective (fun n => j*n) := fun _ _ => Nat.eq_of_mul_eq_mul_left hj
  refine (hi.hasSum_iff (f:=fun n : ℕ => (dil j a n:ℝ)/((b:ℝ)^n-1)) ?_).mp ?_
  · intro x hx
    have hd : ¬j ∣ x := fun ⟨k,e⟩ => hx ⟨k,e.symm⟩
    simp [dil,hd]
  refine h.2.congr_fun fun n => ?_
  simp [dil,pow_mul,hj]

theorem oddsSeries (hb : 2 ≤ b) (A : ℕ → Bool) : Series b (odds A) (value b (odds A)) := by
  have h : ∀ n, |odds A n| ≤ (↑(1:ℕ):ℤ) := by
    intro n;simp only [odds,digit];split_ifs <;> simp
  exact ⟨⟨1,h⟩,(expansion hb h).1.hasSum⟩

theorem signedSeries (hb : 2 ≤ b) (A : ℕ → Bool) :
    Series b (reflect A) (L (-(b:ℝ)) A) := by
  have h := ((digitSeries hb A).add ((oddsSeries hb A).scale (-2))).add
    (((oddsSeries (b:=b^2) (by nlinarith) A).dilate (by decide)).scale 2)
  suffices h' : L (-(b:ℝ)) A = L b A + ((-2:ℤ):ℝ)*value b (odds A) +
      ((2:ℤ):ℝ)*value (b^2) (odds A) by rw [h'];exact h
  have h0 := ((digitSeries hb A).2.add (((oddsSeries hb A).2).mul_left ((-2:ℤ):ℝ))).add
    (((oddsSeries (b:=b^2) (by nlinarith) A).2).mul_left ((2:ℤ):ℝ))
  apply (h0.congr_fun (g:=fun n : ℕ => if A n then 1/((-(b:ℝ))^n-1) else 0) ?_).tsum_eq
  intro n
  by_cases ha : A n = true
  · rcases Nat.even_or_odd n with he|ho
    · by_cases hn : n = 0 <;>
        simp [digit,odds,hn,ha,he.neg_pow,Nat.not_odd_iff_even.mpr he]
    have hn : n ≠ 0 := fun e => by simp [e] at ho
    have he' : ((b:ℝ)^2)^n = ((b:ℝ)^n)^2 := by rw [← pow_mul,mul_comm 2 n,pow_mul]
    simp only [digit,odds,ha,hn,ne_eq,not_false_eq_true,and_self,ite_true,ho,ho.neg_pow,
      Int.cast_one,Int.cast_neg,Int.cast_ofNat,Nat.cast_pow,he']
    have hh : 1 < (b:ℝ)^n := one_lt_pow₀ (by exact_mod_cast (show 1 < b from hb)) hn
    generalize (b:ℝ)^n = x at *
    have h₁ : x-1 ≠ 0 := by linarith
    have h₂ : x^2-1 ≠ 0 := by nlinarith
    have h₃ : -x-1 ≠ 0 := by linarith
    field_simp
    ring
  simp [digit,odds,ha]

theorem plusSeries (hb : 2 ≤ b) (A : ℕ → Bool) (hj : 0 < j) :
    Series b (dil j (digit A)) (plus b A j) := by
  have h : 2 ≤ b^j := hb.trans (by simpa using pow_le_pow_right₀ (by omega : 1 ≤ b) hj)
  unfold plus
  rw [← Nat.cast_pow]
  exact (digitSeries h A).dilate hj

theorem minusSeries (hb : 2 ≤ b) (A : ℕ → Bool) (hj : Odd j) :
    Series b (dil j (reflect A)) (minus b A j) := by
  have hj' : 0 < j := Nat.pos_of_ne_zero (fun e => by simp [e] at hj)
  have h : 2 ≤ b^j := hb.trans (by simpa using pow_le_pow_right₀ (by omega : 1 ≤ b) hj')
  unfold minus
  rw [hj.neg_pow,← Nat.cast_pow]
  exact (signedSeries h A).dilate hj'

end PowerClasses
