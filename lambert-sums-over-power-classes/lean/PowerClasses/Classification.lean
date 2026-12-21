module

public import PowerClasses.Scalar

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Polynomial
open scoped Classical

def Exceptional (A : ℕ → Bool) (r : ℕ) :=
  (∀ n : ℕ, Odd n → A n = false) ∨
    ∃ S : Finset ℕ, Pattern A r S ∧ (∑ i ∈ S, (X:ℚ[X])^i) ∣ 1-X^r

namespace Layers
variable {r n : ℕ} {A : ℕ → Bool} {s t : Finset ℕ} {c d : ℕ → ℤ}

theorem remove_factor {S : Finset ℕ} (hS : 0 ∈ S)
    (hd : (∑ i ∈ S, (X:ℚ[X])^i) ∣ (1-X)*(1-X^r)) :
    (∑ i ∈ S, (X:ℚ[X])^i) ∣ 1-X^r := by
  refine IsCoprime.dvd_of_dvd_mul_left ?_ hd
  rw [isCoprime_iff_aeval_ne_zero]
  intro K _ _ _ z
  by_cases hz : z = 1
  · left
    have h : 0 < S.card := card_pos.mpr ⟨0,hS⟩
    let : CharZero K := ⟨fun m n he => Nat.cast_injective ((algebraMap ℚ K).injective (by simpa using he))⟩
    simp [hz,card_pos.mp h |>.ne_empty]
  right
  simp [sub_ne_zero.mpr (Ne.symm hz)]

theorem coordinate (A : ℕ → Bool) (r i : ℕ) (hn : Odd n) :
    ((mask A r).coeff i) n = if i < r ∧ A (2^i*n) = true then 1 else 0 := by
  have h : n ≠ 0 := by rintro rfl;simp at hn
  rw [mask_coeff]
  by_cases hi : i < r <;> simp [hi,at_odd hn,digit,h]

theorem common (ha : Classes A r) (hr : 0 < r) (hn : Odd n) (ha' : A n = true)
    (u : R) (U : ℂ[X]) (hm : mask A r = C u * U.map ι)
    (hd : U ∣ (1-X)*(1-X^r)) : Exceptional A r := by
  let S := (range r).filter fun i => A (2^i*n) = true
  have hS : 0 ∈ S := by simp [S,hr,ha']
  have key (t i : ℕ) (ht : Odd t) :
      U.coeff i * u t = if i < r ∧ A (2^i*t) = true then 1 else 0 := by
    rw [← scalar_at,← hm,coordinate A r i ht]
  have h0 : U.coeff 0 * u n = 1 := by simpa [hr,ha'] using key n 0 hn
  right
  refine ⟨S,⟨filter_subset ..,hS,fun m => ha.2 2 m (by decide),?_⟩,remove_factor hS ?_⟩
  · intro t ht i hi
    have hx : U.coeff i * u t = (U.coeff i * u n)*(U.coeff 0 * u t) := by
      conv_lhs => rw [← mul_one (U.coeff i * u t),← h0]
      ring
    rw [key t i ht,key n i hn,key t 0 ht] at hx
    simp only [hr,hi,true_and,pow_zero,one_mul] at hx
    simp only [S,mem_filter,mem_range,hi,true_and]
    split_ifs at hx <;> first | tauto | norm_num at hx
  · have he : (∑ i ∈ S, (X:ℚ[X])^i).map (algebraMap ℚ ℂ) = C (u n) * U := by
      ext i
      rw [coeff_map,coeff_C_mul,mul_comm,key n i hn]
      simp [S,coeff_X_pow]
    apply (map_dvd_map' (algebraMap ℚ ℂ)).mp
    rw [he]
    simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,map_X,Polynomial.map_pow]
    have hh : u n ≠ 0 := fun hz => by simp [hz] at h0
    exact (IsUnit.mul_left_dvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hh))).mpr hd

theorem necessary (ha : Classes A r) (hr : 0 < r) (hs : ∀ i ∈ s, 0 < i)
    (ht : ∀ i ∈ t, Odd i) (h : ¬∀ i ∈ t, d i = 0)
    (hz : ∀ n, 0 < n → group s t c d A n = 0) : Exceptional A r := by
  by_cases ho : ∀ n, Odd n → A n = false
  · exact .inl ho
  have hne := mul_ne_zero (D_ne ht h) (O_ne ho)
  obtain ⟨M,_,he⟩ := identity ha hs ht hz
  let F : ℂ[X] := (1-X)*(1-X^r)
  have heq : mask A r * (M+C (D t d)) = C (2*(D t d*O A)) * F.map ι := by
    rw [mul_comm,he]
    rw [C_mul]
    simp [F,map_ofNat]
    ring
  have h0 : mask A r * (M+C (D t d)) ≠ 0 := by
    rw [heq]
    apply mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (by norm_num) hne))
    apply Polynomial.map_ne_zero (f:=ι)
    intro h'
    have hh := congrArg (eval 0) h'
    simp [F,hr.ne'] at hh
  obtain ⟨u,U,hu,hd⟩ := scalar _ _ _ _ heq h0
  push Not at ho
  obtain ⟨n,hn,h'⟩ := ho
  exact common ha hr hn (by simpa using h') u U hu hd

end Layers
end PowerClasses
