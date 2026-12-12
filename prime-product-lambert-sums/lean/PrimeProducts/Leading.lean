module

public import PrimeProducts.Assemble
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

def mass (I : Finset ℕ) (z : ℕ → ℤ) := ∑ j ∈ I, |(z j:ℝ)|

def top (I : Finset ℕ) (z : ℕ → ℤ) (d : ℕ) : Prop :=
  d ∈ I ∧ z d ≠ 0 ∧ ∀ j ∈ I, z j ≠ 0 → j ≤ d

theorem degree (I : Finset ℕ) (z : ℕ → ℤ) (h : ∃ j ∈ I, 2 ≤ j ∧ z j ≠ 0) :
    ∃ d, 2 ≤ d ∧ top I z d := by
  obtain ⟨j,hj,hj',hn⟩ := h
  let F := I.filter fun i => z i ≠ 0
  have hv : j ∈ F := mem_filter.mpr ⟨hj,hn⟩
  have hf : F.Nonempty := ⟨_,hv⟩
  obtain ⟨hi,he⟩ := mem_filter.mp (max'_mem F hf)
  exact ⟨F.max' hf,hj'.trans (le_max' F j hv),hi,he,fun _ ha hb => le_max' F _ (mem_filter.mpr ⟨ha,hb⟩)⟩

theorem form_bound (I : Finset ℕ) (z : ℕ → ℤ) (d n : ℕ) (N : ℝ)
    (hd : ∀ j ∈ I, z j ≠ 0 → j ≤ d) (hn : (n:ℝ) ≤ N) (hp : 1 ≤ N) :
    |(form I z n:ℝ)| ≤ mass I z * N^d := by
  rw [form,Int.cast_sum,mass,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
  by_cases hz : z j = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h : (n.choose j:ℝ) ≤ (n:ℝ)^j := by exact_mod_cast Nat.choose_le_pow n j
  exact h.trans ((pow_le_pow_left₀ (by positivity) hn j).trans (pow_le_pow_right₀ hp (hd j hj hz)))

def slack (d : ℕ) : ℝ := 2 * 2^d * d.factorial

theorem slack_pos (d : ℕ) : 0 < slack d := by
  have := Nat.factorial_pos d
  unfold slack
  positivity

theorem dominant (I : Finset ℕ) (z : ℕ → ℤ) (d n T : ℕ)
    (hd : top I z d) (hd' : 2 ≤ d)
    (hT : 2*d ≤ T) (hn : T ≤ n) (hn' : n ≤ T+T)
    (hB : slack d * mass I z * 2^(d-1) ≤ T) :
    (T:ℝ)^d ≤ slack d * |(form I z n:ℝ)| := by
  have hs := slack_pos d
  have hm : 0 ≤ mass I z := sum_nonneg fun _ _ => abs_nonneg _
  have hl : (T:ℝ)^d ≤ slack d / 2 * (n.choose d:ℝ) := by
    have hv : (T:ℝ) ≤ 2*((n+1-d:ℕ):ℝ) := by exact_mod_cast (show T ≤ 2*(n+1-d) by omega)
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hv d
    rw [mul_pow] at hh
    have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos _
    have hc := (div_le_iff₀ hf).mp (Nat.pow_le_choose (α:=ℝ) d n)
    unfold slack
    nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2^d)]
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have he : ∀ j ∈ I.erase d, z j ≠ 0 → j ≤ d-1 := by
    intro j hj hz
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    have := hd.2.2 j hj' hz
    omega
  have herr := form_bound _ _ _ n (2*T) he (by exact_mod_cast (show n ≤ 2*T by omega)) (by linarith)
  have hm' : mass (I.erase d) z ≤ mass I z :=
    sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun _ _ _ => abs_nonneg _
  have hh : slack d * |(form (I.erase d) z n:ℝ)| ≤ (T:ℝ)^d := by
    apply (mul_le_mul_of_nonneg_left herr hs.le).trans
    rw [mul_pow,← mul_assoc,← mul_assoc]
    calc
      _ ≤ (T:ℝ) * T^(d-1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by gcongr) hB
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have ha : (n.choose d:ℝ) ≤ |(form I z n:ℝ)| + |(form (I.erase d) z n:ℝ)| := by
    have h₁ : (1:ℝ) ≤ |(z d:ℝ)| := by exact_mod_cast Int.one_le_abs hd.2.1
    have hv : form I z n - form (I.erase d) z n = z d * (n.choose d:ℤ) := by
      unfold form
      exact sub_eq_of_eq_add (add_sum_erase _ _ hd.1).symm
    have hh' := abs_sub (form I z n:ℝ) (form (I.erase d) z n:ℝ)
    rw [← Int.cast_sub,hv,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast] at hh'
    exact (le_mul_of_one_le_left (by positivity) h₁).trans hh'
  linarith [mul_le_mul_of_nonneg_left ha hs.le]

end PrimeProducts
