module

public import ReciprocalMass.Sample

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real
open scoped Classical

variable {R K L M a : ℕ} {f g : Weight}

theorem avg_sum {ι : Type} (S : Finset ι) (u : ι → Weight) :
    avg L (fun n => ∑ i ∈ S, u i n) = ∑ i ∈ S, avg L (u i) := by
  simp only [avg]
  rw [sum_comm,sum_div]

theorem avg_sub (f g : Weight) : avg L (f-g) = avg L f - avg L g := by
  simp only [avg, Pi.sub_apply, sum_sub_distrib,sub_div]

theorem avg_scale (r : ℝ) (f : Weight) : avg L (fun i => r*f i) = r*avg L f := by
  rw [avg,← mul_sum,mul_div_assoc,avg]

theorem expansion (h : Period K f) (hK : 0 < K) (n : ℕ) :
    f n = ∑ i ∈ range K, f i * mask K i 1 n := by
  rw [sum_eq_single_of_mem (n%K) (mem_range.mpr (Nat.mod_lt n hK))]
  · have hn : n ≡ n%K [MOD K] := by simp [Nat.ModEq]
    rw [mask,mark_yes hn,Pi.one_apply,mul_one,mul_one]
    exact h _ _ hn
  intro i hi hne
  have hn : ¬ n ≡ i [MOD K] := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hi)]
    exact Ne.symm hne
  rw [mask,mark_no hn,zero_mul,mul_zero]

theorem avg_period (h : Period K f) (hL : 0 < L) (hd : K ∣ L) :
    avg L f = ∑ i ∈ range K, f i * (1 / (K:ℝ)) := by
  have hk := Nat.pos_of_dvd_of_pos hd hL
  trans avg L (fun n => ∑ i ∈ range K, f i * mask K i 1 n)
  · exact congrArg (avg L) (funext (expansion h hk))
  rw [avg_sum _ (fun i n => f i * mask K i 1 n)]
  exact sum_congr rfl fun i _ => by rw [avg_scale,indicator hL i hk hd]

theorem independent (a : ℕ) (h : Period K f) (hL : 0 < L) (hk : K ∣ L)
    (hm : M ∣ L) (hc : M.Coprime K) : avg L (mask M a f) = avg L f / M := by
  have hK := Nat.pos_of_dvd_of_pos hk hL
  have hM := Nat.pos_of_dvd_of_pos hm hL
  let c (i) := (Nat.chineseRemainder hc a i).val
  have he (n : ℕ) : mask M a f n = ∑ i ∈ range K, f i * mask (M*K) (c i) 1 n := by
    rw [mask,expansion h hK n,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mask,mask,Pi.one_apply,mul_one,mul_one,mul_left_comm,mark_pair,crt hc]
  rw [funext he,avg_sum _ (fun i n => f i * mask (M*K) (c i) 1 n),avg_period h hL hk,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_scale,indicator hL _ (Nat.mul_pos hM hK) (hc.mul_dvd_of_dvd_of_dvd hm hk),
    Nat.cast_mul]
  ring

theorem independent_shift {j : ℕ} (h : Period K f) (hL : 0 < L) (hk : K ∣ L)
    (hm : M ∣ L) (hc : M.Coprime K) :
    avg L (fun n => mark (M ∣ n+j) * f n) = avg L f / M := by
  let a := M - j%M
  have ha : M ∣ a+j := by
    unfold a
    rw [show M-j%M+j = M + j/M*M by
      have := Nat.mod_lt j (Nat.pos_of_dvd_of_pos hm hL)
      have hi := Nat.mod_add_div j M
      rw [mul_comm (j/M)]
      omega]
    exact dvd_add (dvd_refl _) (dvd_mul_left ..)
  have he (n) : M ∣ n+j ↔ n ≡ a [MOD M] := by
    constructor
    · intro hw
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl j)
        ((Nat.modEq_zero_iff_dvd.mpr hw).trans (Nat.modEq_zero_iff_dvd.mpr ha).symm)
    · exact fun hw => ((hw.add_right j).dvd_iff (dvd_refl M)).mpr ha
  simp_rw [he]
  exact independent a h hL hk hm hc

end ReciprocalMass.Sieve
