module

public import LambertVariation.SumCost

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

def plain : Rules := fun _ => {0}
def density (p : ℕ) : ℝ := 1/p
def event (p n : ℕ) := mark (p ∣ n)
def modulus (S : Finset ℕ) := ∏ p ∈ S, p
def price (S : Finset ℕ) := 1 + ∑ p ∈ S, (p:ℝ)

def trunc : List ℕ → ℕ → (ℕ → ℝ) → ℝ
  | [],_,_ => 1
  | _::_,0,_ => 1
  | p::L,k+1,u => trunc L (k+1) u - u p * trunc L k u

variable {I : Type} {L : List ℕ} {K p k n : ℕ} {S : Finset ℕ}

theorem trunc_zero (L : List ℕ) (u : ℕ → ℝ) : trunc L 0 u = 1 := by cases L <;> rfl

theorem plain_rate (p) : rate plain p = density p := by simp [rate,plain,density]

theorem plain_fit (h : ∀ p ∈ S, Nat.Prime p) : Fit plain S := by
  intro p hp
  exact ⟨h p hp,by simp [plain,(h p hp).pos],by simpa [plain] using (h p hp).two_le⟩

theorem modulus_pos (h : Fit plain S) : 0 < modulus S := prod_pos fun p hp => (h.primes p hp).pos

theorem trunc_bound (hl : L.Nodup) (h : Fit plain L.toFinset) (k : ℕ) :
    |trunc L k density-vol plain L.toFinset| ≤ bulk plain L.toFinset*(1/2)^k := by
  induction L generalizing k with
  | nil => simp [trunc,vol,bulk]
  | cons p L ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons] at h ⊢
    have hs := h.sub (subset_insert p _)
    cases k with
    | zero =>
      rw [trunc_zero,pow_zero,mul_one]
      exact le_trans (abs_le.mpr (by constructor <;> linarith [h.vol_pos,h.vol_le]) :
        |1 - vol plain (insert p L.toFinset)| ≤ 1) (one_bulk ..)
    | succ k =>
      rw [trunc,← plain_rate]
      exact error_step (by simpa using hl.1) k (ih hl.2 hs _) (ih hl.2 hs _)

theorem majorizes (hl : L.Nodup) (h : Fit plain L.toFinset) (k n : ℕ) :
    (Even k → allow plain L.toFinset n ≤ trunc L k (fun p => event p n)) ∧
    (¬Even k → trunc L k (fun p => event p n) ≤ allow plain L.toFinset n) := by
  induction L generalizing k with
  | nil => simp [trunc,allow,mark]
  | cons p L ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons] at h ⊢
    have hs := h.sub (subset_insert p _)
    cases k with
    | zero =>
      simp only [trunc_zero,Even.zero,not_true_eq_false,false_implies,true_implies,and_true]
      unfold allow mark
      split <;> norm_num
    | succ k =>
      have he : hit p (plain p) n = event p n := by
        rw [hit_eq (h p (mem_insert_self ..)).2.1]
        simp [event,plain,Nat.dvd_iff_mod_eq_zero]
      rw [trunc,allow_insert h,he,Nat.even_add_one]
      constructor
      · intro hk
        exact sub_le_sub ((ih hl.2 hs (k+1)).1 (Nat.even_add_one.mpr hk))
          (mul_le_mul_of_nonneg_left ((ih hl.2 hs k).2 hk) (mark_nn _))
      · intro hk
        exact sub_le_sub ((ih hl.2 hs (k+1)).2 (mt Nat.even_add_one.mp hk))
          (mul_le_mul_of_nonneg_left ((ih hl.2 hs k).1 (not_not.mp hk)) (mark_nn _))

theorem price_step (hp : p ∉ S) (k : ℕ) :
    price S^(k+1)+(p:ℝ)*price S^k ≤ price (insert p S)^(k+1) := by
  have he : price (insert p S) = price S + p := by rw [price,price,sum_insert hp];ring
  have h : 0 ≤ price S := by exact add_nonneg zero_le_one (sum_nonneg fun _ _ => by positivity)
  have ht := pow_le_pow_left₀ h (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) p)) k
  rw [he,pow_succ,pow_succ,mul_comm _ (price S),← add_mul,mul_comm (_^k) (price S + _)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem pay (hl : L.Nodup) (k : ℕ) (u : ℕ → Test I)
    (h : ∀ p ∈ L.toFinset, Charge K (u p) p) :
    Charge K (fun x => trunc L k (fun p => u p x)) (price L.toFinset^k) := by
  induction L generalizing k with
  | nil => simp only [List.toFinset_nil,price,sum_empty,add_zero,one_pow];exact Charge.one K
  | cons p L ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons] at h ⊢
    have hh (k) := ih hl.2 k (fun i hi => h i (mem_insert_of_mem hi))
    cases k with
    | zero => rw [pow_zero];exact Charge.one K
    | succ k =>
      exact ((hh (k+1)).sub ((h p (mem_insert_self ..)).mul (hh k))).raise
          (price_step (by simpa using hl.1) _)

end LambertVariation.Mesh
