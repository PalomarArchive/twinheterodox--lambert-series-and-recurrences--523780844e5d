module

public import LambertVariation.Roster

@[expose] public section
noncomputable section
namespace LambertVariation.Walk
open Finset Real Sieve
open scoped Classical

variable {S : Finset ℕ} {M s g d v A B : ℕ} {L y : ℝ} {D : Sample}

theorem spacing (hm : 0 < M) (hl : 0 ≤ L)
    (h : ∀ n ∈ S, ∀ m ∈ S, m ≤ n → n ≡ m [MOD M] ∧ (n:ℝ) ≤ m+L) :
    (S.card:ℝ) ≤ L/M + 1 := by
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    have hi (n : ℕ) (hn : n ∈ S) : m ≤ n := min'_le _ _ hn
    have ha (n : ℕ) (hn : n ∈ S) : (n-m)/M*M=n-m :=
      Nat.div_mul_cancel ((Nat.modEq_iff_dvd' (hi n hn)).mp
        (h n hn m (min'_mem S hs) (hi n hn)).1.symm)
    have hs' : S.card ≤ (range (⌊L/M⌋₊+1)).card := by
      refine card_le_card_of_injOn (fun n => (n-m)/M) ?_ ?_
      · intro n hn
        rw [mem_coe,mem_range,Nat.lt_succ_iff]
        apply Nat.le_floor
        rw [le_div_iff₀ (by positivity),← Nat.cast_mul,ha n hn,Nat.cast_sub (hi n hn)]
        exact sub_le_iff_le_add.mpr (by rw [add_comm];exact (h n hn m (min'_mem S hs) (hi n hn)).2)
      · intro n hn k hk he
        have he' := congrArg (· * M) (show (n-m)/M=(k-m)/M from he)
        rw [ha n hn,ha k hk] at he'
        have := hi n hn
        have := hi k hk
        omega
    rw [card_range] at hs'
    exact (Nat.cast_le.mpr hs').trans (by push_cast;gcongr;exact Nat.floor_le (by positivity))
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  positivity

def between (A B d v : ℕ) := A*v ≤ d ∧ d < B*v

structure Narrow (A B : ℕ) (y : ℝ) : Prop where
  pos : 0 < A
  ratio : (B:ℝ) ≤ A+exp (-3*y)*A

theorem Narrow.diameter {w : ℕ} (h : Narrow A B y) (hv : between A B d v)
    (hw : between A B d w) : (v:ℝ) ≤ w+exp (-3*y)*w := by
  have hh : (A:ℝ)*v < B*w := by exact_mod_cast hv.1.trans_lt hw.2
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<A by exact_mod_cast h.pos)
  exact (hh.le.trans (mul_le_mul_of_nonneg_right h.ratio (by positivity))).trans_eq (by ring)

structure Margin (D : Sample) (y : ℝ) : Prop where
  signal : 1 ≤ exp (-3*y)*((D.R:ℝ)/D.W)
  sieve : exp (-y) ≤ vol D.A D.S

theorem Margin.convert (h : Margin D y) {p : ℕ → Prop} {c : ℝ} (hc : 0 ≤ c)
    (hp : (D.pool.filter p).card ≤ c*exp (-3*y)*((D.R:ℝ)/D.W)) :
    D.Loss p (c*exp (-2*y)) := by
  rw [Sample.Loss,count_mark,Sample.base]
  refine hp.trans ?_
  rw [show -3*y = -y+ -2*y by ring,exp_add]
  have hh := mul_le_mul_of_nonneg_left h.sieve
    (show 0 ≤ (D.R:ℝ)/D.W * (c*exp (-2*y)) by positivity)
  convert hh using 1 <;> ring

def last (s g A B d n : ℕ) := between A B d ((n+s)/g)

theorem terminal (h : Margin D y) (hh : Narrow A B y) (hs : s ≤ 2*D.R)
    (hg : (D.a+s).gcd D.W = g) :
    D.Loss (last s g A B d) (4*exp (-2*y)) := by
  refine h.convert (by norm_num) ?_
  refine (spacing D.hw (show 0 ≤ exp (-3*y)*(3*D.R) by positivity) ?_).trans ?_
  · intro n hn m hm _
    obtain ⟨hn,hv⟩ := mem_filter.mp hn
    obtain ⟨hm,hw⟩ := mem_filter.mp hm
    refine ⟨(D.mem.mp hn).2.1.trans (D.mem.mp hm).2.1.symm,?_⟩
    have he (k) (hk : k ∈ D.pool) : (k+s)/g*g=k+s := Nat.div_mul_cancel (by
      rw [← hg,← D.gcd_at hk];exact Nat.gcd_dvd_left ..)
    have ht := mul_le_mul_of_nonneg_right (hh.diameter (d:=d) hv hw) (Nat.cast_nonneg (α:=ℝ) g)
    rw [add_mul,mul_assoc (exp _),← Nat.cast_mul,← Nat.cast_mul,he _ hn,he _ hm] at ht
    have hb : (↑(m+s):ℝ) ≤ 3*D.R := by
      exact_mod_cast (show m+s ≤ 3*D.R by have := (D.mem.mp hm).1;omega)
    push_cast at ht hb
    linarith [mul_le_mul_of_nonneg_left hb (exp_pos (-3*y)).le]
  · have he := h.signal
    linarith only [he,show exp (-3*y)*(3*D.R)/D.W=3*(exp (-3*y)*((D.R:ℝ)/D.W)) by ring]

end LambertVariation.Walk
