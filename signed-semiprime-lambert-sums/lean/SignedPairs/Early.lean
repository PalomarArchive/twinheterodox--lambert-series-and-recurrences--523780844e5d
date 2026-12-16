module

public import SignedPairs.Records
public import PrimeWords.Tail

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords PrimeWords.Screen
namespace Grid

variable {s K D L H : ℕ} (G : Grid s K D L H)

theorem cancel {k : ℕ} (hk : 0 < k) (ht : k ≤ K) (x : ℕ) (f : ℕ → ℤ) :
    ∑ j, G.A.r.ε j * contribution f (x+G.A.shift k j) = 0 := by
  apply G.A.r.equal_sum k hk ht
  intro j j' he
  rw [G.A.shift_eq,G.A.shift_eq,he]

variable {G} {f : ℕ → ℤ} {b n n' k : ℕ} {x x' : Fin D → ℕ}
  {m m' : Fin D → Fin s → ℕ}

theorem early (w : G.Rows n x m) (w' : G.Rows n' x' m')
    (hf : Supported f) (he : G.record f b n = G.record f b n')
    (i) (hk : 0 < k) (ht : k ≤ K) :
    (b:ℤ)^K ∣ weighted G.A.r.ε (m i) (contribution f) k -
      weighted G.A.r.ε (m' i) (contribution f) k := by
  rw [weighted,weighted,← sub_zero (∑ j, G.A.r.ε j * contribution f (m i j + k)),
    ← G.cancel hk ht (x i) f, ← sub_zero (∑ j, G.A.r.ε j * contribution f (m' i j + k)),
    ← G.cancel hk ht (x' i) f, ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (match_cell he hk ht i j)
  rw [Nat.cast_pow] at hd
  have hl := ht.trans G.A.range.le
  rw [w.delete hf hk hl,w'.delete hf hk hl]
  convert dvd_mul_of_dvd_right hd (G.A.r.ε j) using 1
  ring

end Grid

open PrimeWords

theorem clear_early {a : ℕ → ℤ} {b K : ℕ} (hb : 2 ≤ b)
    (h : Whole b a) (hd : ∀ k, 0 < k → k ≤ K → (b:ℤ)^K ∣ a k) :
    Whole b (fun k => if k ≤ K then 0 else a k) := by
  obtain ⟨z,hz⟩ := h
  let t := fun i : ℕ => a (i+1) / (b:ℤ)^(i+1)
  have he : HasSum (fun i : ℕ => if i < K then (t i:ℝ) else 0) (↑(∑ i ∈ range K, t i):ℝ) := by
    rw [Int.cast_sum]
    convert hasSum_sum_of_ne_finset_zero
      (f:=fun i : ℕ => if i < K then (t i:ℝ) else 0) (s:=range K)
      (fun i hi => ite_eq_right (mt mem_range.mpr hi)) using 1
    exact sum_congr rfl fun i hi => (ite_eq_left (mem_range.mp hi)).symm
    infer_instance
  refine ⟨z-∑ i ∈ range K, t i,?_⟩
  rw [Int.cast_sub]
  apply (hz.sub he).congr_fun
  intro i
  by_cases hi : i < K
  · have hv : (b:ℤ)^(i+1) ∣ a (i+1) :=
      (pow_dvd_pow _ hi).trans (hd _ (by omega) hi)
    simp only [ite_eq_left hi,ite_eq_left (show i+1 ≤ K from hi),Int.cast_zero,zero_div]
    symm
    apply sub_eq_zero.mpr
    rw [div_eq_iff (by positivity)]
    exact_mod_cast (Int.ediv_mul_cancel hv).symm
  simp [hi,show ¬i+1 ≤ K from hi]


end SignedPairs
