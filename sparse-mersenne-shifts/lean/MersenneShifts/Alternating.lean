module
public import MersenneShifts.Persistence
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {u v : Word} {a d j L M m : ℕ}

def diff (u v : Word) (m : ℕ) := selection u m - selection v m

theorem diff_le (u v : Word) (m : ℕ) : |diff u v m| ≤ 1 := by
  have := selection_range u m
  have := selection_range v m
  rw [diff,abs_le]
  omega

def Clean (u v : Word) (j h y : ℕ) :=
  ∀ i, j ≤ i → ∀ k, h ≤ k → y = k*i → u i = v i

theorem Clean.low (hc : Clean u v j 2 (m+1)) (hj : j ≤ m+1) (hl : m+1 ≤ L) :
    carry u v j L (m+1)-2*carry u v j L m = diff u v (m+1) := by
  apply low_digit hj hl
  rintro i hi ⟨k,hk⟩ hlt
  apply hc _ (mem_Icc.mp hi).1 k _ (hk.trans (mul_comm _ _))
  exact Nat.lt_of_mul_lt_mul_left (by rw [mul_one,← hk]; exact hlt : i*1 < i*k)

theorem odd_step (hc : Clean u v j 3 (2*d+1)) (hj : j ≤ 2*d+1) (hl : 2*d+1 ≤ L) :
    carry u v j L (2*d+1)-2*carry u v j L (2*d) = diff u v (2*d+1) := by
  apply Clean.low _ hj hl
  intro i hi k hk he
  apply hc i hi k _ he
  by_contra! hn
  rw [show k=2 by omega] at he
  omega

theorem even_step (hc : Clean u v j 3 (2*d)) (hj : j ≤ d) (hd : 0 < d) (hl : 2*d ≤ L)
    (hu : plain (u d)) (hv : plain (v d)) :
    carry u v j L (2*d)-2*carry u v j L (2*d-1) = diff u v (2*d) + diff u v d := by
  have h := recur u v j L (2*d-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*d),column,column,← sum_sub_distrib,
      ← add_sum_erase _ _ (mem_Icc.mpr (show j ≤ 2*d ∧ 2*d ≤ L from ⟨by omega,hl⟩))] at h
  have hm : d ∈ (Icc j L).erase (2*d) := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨hj,by omega⟩⟩
  rw [sum_eq_single_of_mem d hm] at h
  · have he (w : Word) : bits (w (2*d)) (2*d) (2*d) = selection w (2*d) := by
      simp [selection,bits,Nat.div_self (show 0 < 2*d by omega)]
    have hf (w : Word) (hw : plain (w d)) : bits (w d) d (2*d) = selection w d := by
      rcases hw with hs|hs <;> simp [bits,selection,hs,unitDigit]
    rw [he,he,hf _ hu,hf _ hv] at h
    unfold diff
    omega
  · intro i hi hne
    obtain ⟨hne',hi⟩ := mem_erase.mp hi
    by_cases hs : i ∣ 2*d
    · obtain ⟨k,hk⟩ := hs
      have hk' : 3 ≤ k := by
        by_contra! hh
        interval_cases k <;> omega
      rw [hc i (mem_Icc.mp hi).1 k hk' (hk.trans (mul_comm _ _)),sub_self]
    · simp [bits,hs]

theorem alternating {e f : ℤ} (hj : j ≤ a) (ha : 0 < a) (hl : 2*(a+M+3) ≤ L)
    (he : |e| = 1) (hf : |f| ≤ 1)
    (hg : ∀ d, a < d → d ≤ a+M+3 → diff u v d = e ∧ plain (u d) ∧ plain (v d))
    (hh : ∀ y, 2*a < y → y ≤ 2*(a+M+3) → diff u v y = f ∧ Clean u v j 3 y)
    (hc : |carry u v j L (2*(a+M+3))| ≤ 2^M) : False := by
  apply periodic (c:=fun n => carry u v j L (2*n)) he hf _ hc
  intro n hn hn'
  obtain ⟨hg',hu,hv⟩ := hg (n+1) (by omega) (by omega)
  obtain ⟨hf1,ho⟩ := hh (2*n+1) (by omega) (by omega)
  obtain ⟨hf2,he2⟩ := hh (2*(n+1)) (by omega) (by omega)
  have h1 := odd_step ho (by omega) (by omega : 2*n+1 ≤ L)
  have h2 := even_step he2 (by omega) (by omega) (by omega : 2*(n+1) ≤ L) hu hv
  rw [show 2*(n+1)-1=2*n+1 by omega] at h2
  omega

end MersenneShifts.Stages.Binary
