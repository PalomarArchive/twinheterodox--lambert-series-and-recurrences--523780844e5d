module

public import PowerClasses.OddRing

@[expose] public section
noncomputable section
namespace PowerClasses.Layers
open Filter Finset Polynomial
open scoped Classical

def Tracks (a : ℕ → ℤ) (P : R[X]) := ∀ i, P.coeff i = layer a i

variable {a g : ℕ → ℤ} {P Q : R[X]} {i j k n : ℕ}

theorem tracks_zero : Tracks (fun _ => 0) 0 := by
  intro i;ext n;simp [layer_apply]

theorem Tracks.add (h : Tracks a P) (h' : Tracks g Q) :
    Tracks (fun n => a n + g n) (P+Q) := by
  intro i;rw [coeff_add,h,h',add_layer]

theorem Tracks.sub (h : Tracks a P) (h' : Tracks g Q) :
    Tracks (fun n => a n - g n) (P-Q) := by
  intro i;rw [coeff_sub,h,h',sub_layer]

theorem Tracks.unique (h : Tracks a P) (h' : Tracks a Q) : P = Q :=
  by ext1;ext1 i;exact (h i).trans (h' i).symm

theorem Tracks.congr (h : Tracks a P) (he : ∀ n, 0 < n → a n = g n) : Tracks g P := by
  intro i
  rw [h]
  ext n
  by_cases hn : Odd n
  · have hp : 0 < n := Nat.pos_of_ne_zero (by rintro rfl;simp at hn)
    rw [at_odd hn,at_odd hn,he _ (by positivity)]
  rw [at_even hn,at_even hn]

theorem layer_shift (a : ℕ → ℤ) (i j : ℕ) :
    layer (dil (2^j) a) (i+j) = layer a i := by
  ext n
  simp [layer_apply,dil,pow_add,mul_comm (2^i),mul_assoc]

theorem layer_short (a : ℕ → ℤ) (h : i < j) : layer (dil (2^j) a) i = 0 := by
  ext n
  by_cases hn : Odd n
  · have hd : ¬ 2^j ∣ 2^i*n := by
      intro hd'
      have h0 := dvd_trans (pow_dvd_pow 2 h) hd'
      rw [pow_succ] at h0
      exact (Nat.not_even_iff_odd.mpr hn)
        (even_iff_two_dvd.mpr ((Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^i)) h0))
    simp [at_odd hn,dil,hd]
  simp [at_even hn]

theorem Tracks.shift (h : Tracks a P) (j : ℕ) : Tracks (dil (2^j) a) (X^j*P) := by
  intro i
  rw [mul_comm]
  by_cases hj : i < j
  · rw [layer_short _ hj,coeff_mul_X_pow',ite_eq_right (not_le.mpr hj)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
  rw [hk,add_comm j,coeff_mul_X_pow,layer_shift,h]

theorem Tracks.odd (h : Tracks a P) (hj : Odd j) (c : ℤ) :
    Tracks (fun n => c*dil j a n) (C (mass j c)*P) := by
  intro i
  rw [coeff_C_mul,h,odd_dilate hj]

theorem dil_dil (i j : ℕ) (a : ℕ → ℤ) : dil i (dil j a) = dil (i*j) a := by
  ext n
  by_cases h : i ∣ n
  · simp only [dil,h,ite_true,Nat.dvd_div_iff_mul_dvd h,Nat.div_div_eq_div_mul]
  simp [dil,h,show ¬i*j ∣ n from fun he => h ((dvd_mul_right ..).trans he)]

theorem multiplier (s : Finset ℕ) (c : ℕ → ℤ) (hs : ∀ i ∈ s, 0 < i) :
    ∃ M : R[X], ∀ {a : ℕ → ℤ} {P : R[X]}, Tracks a P → Tracks (mix s c a) (M * P) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by intro a P _;rw [zero_mul];exact tracks_zero.congr (by simp [mix])⟩
  | @insert i s hn ih =>
    obtain ⟨M,hm⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    obtain ⟨k,t,ht,hi⟩ := Nat.exists_eq_two_pow_mul_odd (hs i (mem_insert_self ..)).ne'
    refine ⟨C (mass t (c i))*X^k + M,?_⟩
    intro a P hp
    have h := (((hp.shift k).odd ht (c i)).add (hm hp))
    rw [add_mul,mul_assoc]
    refine h.congr fun n _ => ?_
    rw [dil_dil,mul_comm t,← hi]
    simp [mix,sum_insert hn]

end PowerClasses.Layers
