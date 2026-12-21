module

public import FormPrimes.Power.Forcing

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

variable {a g : ℕ → ℤ} {b u v m J L i j : ℕ} {E : Finset ℕ}

def Same (E : Finset ℕ) (u v : ℕ) := ∀ e ∈ E, e ∣ u ↔ e ∣ v

theorem agree_sum (hu : 0 < u) (hv : 0 < v)
    (he : ∀ d, 0 < d → (d ∣ u ∨ d ∣ v) → a d ≠ g d → d ∈ E)
    (hs : Same E u v) :
    contribution a u - contribution a v = contribution g u - contribution g v := by
  have eq (n : ℕ) (hn : 0 < n) (h : n = u ∨ n = v) :
      contribution a n - contribution g n =
        ∑ d ∈ E.filter (fun d => d ∣ n), (a d - g d) := by
    rw [contribution,contribution,← sum_sub_distrib]
    symm
    apply sum_subset
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩
    intro d hd hd'
    apply sub_eq_zero.mpr
    by_contra hd0
    have hx := (Nat.mem_divisors.mp hd).1
    exact hd' (mem_filter.mpr ⟨he d (Nat.pos_of_mem_divisors hd)
      (h.elim (fun h => .inl (h ▸ hx)) (fun h => .inr (h ▸ hx))) hd0,hx⟩)
  have h1 := eq u hu (Or.inl rfl)
  have h2 := eq v hv (Or.inr rfl)
  rw [filter_congr (fun d hd => hs d hd)] at h1
  omega

def block (a : ℕ → ℤ) (b n J : ℕ) := preview a b (fun j => n+j) J

structure Pair (a g : ℕ → ℤ) (b u v J m : ℕ) : Prop where
  equal : ∀ i, 0 < i → i ≤ J → contribution a (u+i) - contribution a (v+i) =
    contribution g (u+i) - contribution g (v+i)
  near : ∃ z : ℤ, |block a b u J - block a b v J - (z:ℝ)| < 1/(b:ℝ)^m

theorem integral {X z : ℤ} (hb : 2 ≤ b)
    (h : |(X:ℝ)/(b:ℝ)^m - z| < 1/(b:ℝ)^m) : (b:ℤ)^m ∣ X := by
  have hp : 0 < (b:ℝ)^m := by positivity
  rw [div_sub' hp.ne',mul_comm ((b:ℝ)^m) (z:ℝ),abs_div,abs_of_pos hp,div_lt_div_iff_of_pos_right hp] at h
  have hz : |X - z*(b:ℤ)^m| < 1 := by exact_mod_cast h
  have he : X - z*(b:ℤ)^m = 0 := by rw [abs_lt] at hz; omega
  exact ⟨z,by rw [mul_comm];exact sub_eq_zero.mp he⟩

theorem Pair.read (H : Pair a g b u v J m) (hb : 2 ≤ b) (hm : 0 < m) (hj : m ≤ J)
    (h : ∀ i, 0 < i → i ≤ J → i ≠ m →
      (b:ℤ)^i ∣ contribution g (u+i) - contribution g (v+i)) :
    (b:ℤ)^m ∣ contribution g (u+m) - contribution g (v+m) := by
  let y (i) := contribution g (u+i) - contribution g (v+i)
  let w (i : ℕ) := if i = m-1 then (0:ℤ) else y (i+1) / (b:ℤ)^(i+1)
  have he : block a b u J - block a b v J =
      (∑ i ∈ range J, w i:ℤ) + (y m:ℝ)/(b:ℝ)^m := by
    have hs (i) (hi : i ∈ range J) :
        readDigit a b (fun j => u+j) i - readDigit a b (fun j => v+j) i =
          (w i:ℝ) + if i = m-1 then (y m:ℝ)/(b:ℝ)^m else 0 := by
      have hu := mem_range.mp hi
      rw [readDigit,readDigit,← sub_div,← Int.cast_sub,H.equal _ (by omega) hu]
      change (y (i+1):ℝ)/_ = _
      unfold w
      split
      · rw [show i+1 = m by omega,Int.cast_zero,zero_add]
      have hw : (b:ℤ)^(i+1) ∣ y (i+1) := h _ (by omega) hu (by omega)
      rw [add_zero,div_eq_iff (by positivity)]
      exact_mod_cast (Int.ediv_mul_cancel hw).symm
    rw [block,block,preview,preview,← sum_sub_distrib,sum_congr rfl hs,sum_add_distrib,
      sum_ite_eq',ite_eq_left (mem_range.mpr (show m-1<J by omega)),Int.cast_sum]
  obtain ⟨z,hz⟩ := H.near
  rw [he] at hz
  apply integral (X:=y m) (z:=z-∑ i ∈ range J, w i) hb
  rw [Int.cast_sub z,show (y m:ℝ)/(b:ℝ)^m - ((z:ℝ) - ↑(∑ i ∈ range J, w i)) =
    ↑(∑ i ∈ range J, w i) + (y m:ℝ)/(b:ℝ)^m - z by ring]
  exact hz

end PowerClasses
