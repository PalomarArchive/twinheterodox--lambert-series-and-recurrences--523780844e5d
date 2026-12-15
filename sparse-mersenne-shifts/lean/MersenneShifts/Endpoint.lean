module
public import MersenneShifts.Records
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {x : ℝ} {A u v : Word} {L J t i k y M C j : ℕ}

def trunc (u : Word) (t : ℕ) : Word := fun d => if d ≤ t then u d else 0

theorem padded (u : Word) (ht : t ≤ L) : totalAt (trunc u t) L = totalAt u t := by
  unfold totalAt
  rw [← sum_subset (range_mono (show t+1 ≤ L+1 by omega))
    (f:=fun d => value d (trunc u t d)) (fun d _ hd => by
      simp only [mem_range] at hd
      simp [trunc,show ¬ d ≤ t by omega,value])]
  exact sum_congr rfl (fun d hd => by simp [trunc,Nat.le_of_lt_succ (mem_range.mp hd)])

theorem mass_eq (h : J ≤ L) (he : ∀ d < J, u d = v d) :
    mass u J L - mass v J L = totalAt u L - totalAt v L := by
  have hh : (∑ d ∈ range J, value d (u d)) = ∑ d ∈ range J, value d (v d) :=
    sum_congr rfl (fun d hd => by rw [he d (mem_range.mp hd)])
  unfold mass totalAt
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sub _ (by omega),sum_Ico_eq_sub _ (by omega),hh]
  ring

def Enough (L C M : ℕ) : Prop := (4:ℤ) + 2*(L+1)*4^C ≤ 2^M

theorem close_carry (h : Enough L C M) (hj : 3 ≤ J) (hL : J ≤ L)
    (hu : ∀ i ≤ L, valid (u i)) (hv : ∀ i ≤ L, valid (v i))
    (he : ∀ d < J, u d = v d) (hy : y ≤ C*J)
    (hx : |totalAt u L - totalAt v L| ≤ 4*z y) : |carry u v J L y| ≤ 2^M := by
  apply le_trans (carry_bound hj (fun d hd => hu d (mem_Icc.mp hd).2)
    (fun d hd => hv d (mem_Icc.mp hd).2) hy _) h
  rw [mass_eq hL he,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^y)]
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [mul_comm, mul_assoc, zinv, mul_one]

structure Trial (x : ℝ) (A u : Word) (i t L : ℕ) : Prop where
  old : Eligible x A i
  later : i < t
  endAt : t ≤ L
  keep : ∀ d < i, u d = A d
  switch : u i = 4
  rest : ∀ d, i < d → plain (u d)
  done : ∀ d, t < d → u d = 0
  lower : x ≤ totalAt u L
  upper : totalAt u L - x < z (2*t)

theorem trial_of_failure (hi : 12 ≤ i) (he : Eligible x A i)
    (hf : Failed x (replaceLast A i) u i t) (ht : t ≤ L) :
    Trial x A (trunc u t) i t L := by
  have hit := hf.later
  have hu := hf.upper
  refine ⟨he,hit,ht,?_,?_,?_,?_,by rw [padded _ ht]; exact hf.lower,?_⟩
  · intro d hd
    simp [trunc,show d ≤ t by omega,hf.plain.1 _ hd.le,replaceLast,hd.ne]
  · simp [trunc,hit.le,hf.plain.1 _ le_rfl,replaceLast]
  · intro d hd
    unfold trunc
    split
    · exact hf.plain.2 _ hd ‹_›
    · exact .inl rfl
  · intro d hd
    simp [trunc,hd.not_ge]
  · rw [padded _ ht,show z (2*t) = z t ^ 2 by unfold z; rw [mul_comm,pow_mul]]
    linarith [(delta_short (show 12 ≤ t by omega)).2.2,sq_nonneg (z t)]

theorem Trial.alphabet (h : Trial x A u i t L) (d : ℕ) : valid (u d) := by
  rcases lt_trichotomy d i with hd|rfl|hd
  · rw [h.keep _ hd]; exact h.old.alphabet _ hd.le
  · exact .inr (.inr h.switch)
  · exact (h.rest _ hd).imp_right Or.inl

variable {s : ℕ}

theorem Trial.bound (h : Trial x A u i t L) (h' : Trial x A v k s L)
    (hM : Enough L C M) (hj : 3 ≤ J) (hi : J ≤ i) (hk : J ≤ k) (hy : y ≤ C*J)
    (ht : y ≤ 2*t) (hs : y ≤ 2*s) : |carry u v J L y| ≤ 2^M := by
  apply close_carry hM hj (hi.trans (h.later.le.trans h.endAt)) (fun d _ => h.alphabet d)
    (fun d _ => h'.alphabet d) (fun d hd => (h.keep _ (by omega)).trans (h'.keep _ (by omega)).symm) hy
  rw [abs_le]
  constructor <;> linarith [h.lower,h'.lower,h.upper,h'.upper,zp y,za ht,za hs]

theorem Trial.single (h : Trial x A u i t L) (hJ : 2*J > i+2)
    {d : ℕ} (hd : J ≤ d) (hne : d ≠ i) : plain (u d) := by
  rcases hne.lt_or_gt with hl|hl
  · rw [h.keep _ hl]
    rcases h.old.alphabet d hl.le with h0|h1|h4
    · exact .inl h0
    · exact .inr h1
    · have := h.old.prior d hl (by rw [h4]; norm_num)
      omega
  exact h.rest _ hl

end MersenneShifts.Stages.Binary
