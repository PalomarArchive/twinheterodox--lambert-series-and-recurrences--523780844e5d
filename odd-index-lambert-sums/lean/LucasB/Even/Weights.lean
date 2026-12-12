module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasInd.Defs

@[expose] public section

/-!
# The weights of the bound `3K` ([P] Theorem 5.1, "the bound 3K")

For `e = d/2` and the round-robin basis `Z_i = {1, …, i}`, the cluster at the point `ω^{2σ}` consists
of the nodes `b` with `e ∣ σ + b`; `cnt e σ n` counts those with `b ≤ n` (so `n_ϱ(i) = cnt e σ i`,
`m_ϱ = cnt e σ K`).  With `K = qe + s₀`, `i = pe + c`, the doubled weight is
`U i = 2u_i = 2p − q − [c < s₀] − 2`, and:

* `U_le`: `U i ≤ 2 n_ϱ(i) − m_ϱ − 2` for every cluster (i.e. `u_i ≤ min_ϱ (n_ϱ(i) − m_ϱ/2) − 1`);
* `sum_U`: `∑_{i<K} U i = −3K`, i.e. `−2 ∑ u_i = 3K`.
-/

open Finset

namespace LucasB.Even

/-- `#{b ∈ [1, n] : e ∣ σ + b}`. -/
def cnt (e σ n : ℕ) : ℕ := ((Icc 1 n).filter (fun b => e ∣ σ + b)).card

theorem cnt_succ (e σ n : ℕ) :
    cnt e σ (n + 1) = cnt e σ n + if e ∣ σ + (n + 1) then 1 else 0 := by
  unfold cnt
  have hI : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hI, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem cnt_add (e σ n : ℕ) : cnt e σ n + σ / e = (σ + n) / e := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt_succ, show σ + (n + 1) = (σ + n) + 1 by ring, Nat.succ_div]
    split_ifs <;> omega

theorem cnt_eq (e σ n : ℕ) (he : 0 < e) : cnt e σ n = (σ % e + n) / e := by
  have h := cnt_add e σ n
  have h2 : (σ + n) / e = (σ % e + n) / e + σ / e := by
    conv_lhs => rw [← Nat.mod_add_div σ e]
    rw [show σ % e + e * (σ / e) + n = (σ % e + n) + (σ / e) * e by ring,
      Nat.add_mul_div_right _ _ he]
  omega

theorem cnt_le (e σ m n : ℕ) (h : m ≤ n) : cnt e σ m ≤ cnt e σ n := by
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩

/-- The doubled weight `U i = 2u_i`. -/
def U (e K i : ℕ) : ℤ :=
  2 * ((i / e : ℕ) : ℤ) - ((K / e : ℕ) : ℤ) - (if i % e < K % e then 1 else 0) - 2

theorem div_split (e s n : ℕ) (he : 0 < e) : (s + n) / e = n / e + (s + n % e) / e := by
  conv_lhs => rw [← Nat.mod_add_div n e]
  rw [show s + (n % e + e * (n / e)) = (s + n % e) + (n / e) * e by ring,
    Nat.add_mul_div_right _ _ he]
  ring

theorem U_le (e σ K i : ℕ) (he : 0 < e) :
    U e K i ≤ 2 * (cnt e σ i : ℤ) - cnt e σ K - 2 := by
  rw [cnt_eq e σ i he, cnt_eq e σ K he, div_split e _ i he, div_split e _ K he]
  have hs := Nat.mod_lt σ he
  have hi := Nat.mod_lt i he
  have hK := Nat.mod_lt K he
  have hA : (σ % e + i % e) / e ≤ 1 := by
    have : (σ % e + i % e) / e < 2 := by
      rw [Nat.div_lt_iff_lt_mul he]; omega
    omega
  have hB : (σ % e + K % e) / e ≤ 1 := by
    have : (σ % e + K % e) / e < 2 := by
      rw [Nat.div_lt_iff_lt_mul he]; omega
    omega
  have hAB : K % e ≤ i % e → (σ % e + K % e) / e ≤ (σ % e + i % e) / e :=
    fun h => Nat.div_le_div_right (by omega)
  unfold U
  generalize (σ % e + i % e) / e = A at hA hAB ⊢
  generalize (σ % e + K % e) / e = B at hB hAB ⊢
  generalize i / e = p
  generalize K / e = q
  split_ifs with hc
  · push_cast; omega
  · have := hAB (by omega); push_cast; omega

theorem block_div (e q c : ℕ) (he : 0 < e) (hc : c < e) : (q * e + c) / e = q := by
  rw [show q * e + c = c + q * e by ring, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt hc,
    zero_add]

theorem block_mod (e q c : ℕ) (hc : c < e) : (q * e + c) % e = c := by
  rw [show q * e + c = c + q * e by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem sum_boole_lt (e s : ℕ) (hs : s ≤ e) :
    ∑ c ∈ range e, (if c < s then (1 : ℤ) else 0) = s := by
  rw [sum_boole]
  have : (range e).filter (fun c => c < s) = range s := by
    ext x; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

theorem sum_blocks (e Q s : ℕ) (he : 0 < e) (hs : s ≤ e) (q : ℕ) :
    ∑ i ∈ range (q * e),
        (2 * ((i / e : ℕ) : ℤ) - (Q : ℤ) - (if i % e < s then 1 else 0)) =
      (e : ℤ) * q * q - e * q - e * q * Q - q * s := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * e = q * e + e by ring, sum_range_add, ih]
    have hblock : ∑ c ∈ range e,
        (2 * (((q * e + c) / e : ℕ) : ℤ) - (Q : ℤ) - (if (q * e + c) % e < s then 1 else 0)) =
        ∑ c ∈ range e, ((2 * (q : ℤ) - Q) - (if c < s then 1 else 0)) := by
      apply sum_congr rfl
      intro c hc
      have hc' := mem_range.mp hc
      rw [block_div e q c he hc', block_mod e q c hc']
    rw [hblock, sum_sub_distrib, sum_boole_lt e s hs, sum_const, card_range]
    push_cast
    ring

theorem sum_aux (e Q s : ℕ) (he : 0 < e) (hs : s < e) :
    ∑ i ∈ range (Q * e + s), (2 * ((i / e : ℕ) : ℤ) - (Q : ℤ) - (if i % e < s then 1 else 0)) =
      -((Q * e + s : ℕ) : ℤ) := by
  rw [sum_range_add, sum_blocks e Q s he hs.le]
  have hlast : ∑ c ∈ range s, (2 * (((Q * e + c) / e : ℕ) : ℤ) - (Q : ℤ) -
        (if (Q * e + c) % e < s then 1 else 0)) = ∑ c ∈ range s, ((Q : ℤ) - 1) := by
    apply sum_congr rfl
    intro c hc
    have hc' := mem_range.mp hc
    rw [block_div e Q c he (by omega), block_mod e Q c (by omega)]
    simp only [hc', ite_true]
    ring
  rw [hlast, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- `∑_{i<K} U i = −3K`, i.e. `−2 ∑ u_i = 3K`. -/
theorem sum_U (e K : ℕ) (he : 0 < e) : ∑ i ∈ range K, U e K i = -3 * (K : ℤ) := by
  have hK : K = (K / e) * e + K % e := by rw [mul_comm]; exact (Nat.div_add_mod K e).symm
  have hs := Nat.mod_lt K he
  have h := sum_aux e (K / e) (K % e) he hs
  rw [← hK] at h
  unfold U
  rw [sum_sub_distrib, h, sum_const, card_range, nsmul_eq_mul]
  ring

end LucasB.Even
