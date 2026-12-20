module
public import FixedShifts.Almost

@[expose] public section
noncomputable section
namespace FixedShifts
open Finset

def unitAt (n : ℕ) : ℝ := 1 / 2^n
theorem unit_pos (n : ℕ) : 0 < unitAt n := by unfold unitAt; positivity
theorem unit_anti : Antitone unitAt :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
theorem unit_step (n : ℕ) : unitAt n = 2 * unitAt (n+1) := by
  unfold unitAt
  rw [pow_succ]
  field_simp

def amount (E : ℕ → Bool) (A : Finset ℕ) := ∑ d ∈ A, weight E (d-1)

structure Near (E : ℕ → Bool) (q : ℝ) (m n : ℕ) (A : Finset ℕ) : Prop where
  last : n ∈ A
  limits : ∀ d ∈ A, m < d ∧ d ≤ n
  above : q ≤ amount E A
  close : amount E A - q < weight E (n-1) - unitAt n

variable {E : ℕ → Bool} {q : ℝ} {m n : ℕ}

theorem selected_prefix (h : q ≤ unitAt m) (n : ℕ) :
    balance (weight E) q n ≤ q ∧ ∃ A : Finset ℕ,
      (∀ d ∈ A, m < d ∧ d ≤ n) ∧ amount E A + balance (weight E) q n = q := by
  induction n with
  | zero => exact ⟨le_rfl,∅,by simp,by simp [amount,balance]⟩
  | succ n ih =>
    obtain ⟨hl,A,ha,he⟩ := ih
    rw [balance]
    split
    · rename_i ht
      have hm : m < n+1 := lt_of_not_ge fun hb => ht.not_ge
        (hl.trans (h.trans ((unit_anti hb).trans (approximation E n).1)))
      have hn : n+1 ∉ A := fun hg => (Nat.lt_succ_self n).not_ge (ha _ hg).2
      refine ⟨by linarith [pos E n],insert (n+1) A,fun d hd => ?_,?_⟩
      · rcases mem_insert.mp hd with rfl|hd
        · exact ⟨hm,le_rfl⟩
        · exact ⟨(ha d hd).1,(ha d hd).2.trans (Nat.le_succ _)⟩
      · unfold amount at he ⊢
        rw [sum_insert hn,Nat.add_sub_cancel]
        linarith
    · exact ⟨hl,A,fun d hd => ⟨(ha d hd).1,(ha d hd).2.trans (Nat.le_succ _)⟩,he⟩

theorem survives (h : q ≤ unitAt m)
    (hn : ∀ j ≤ n, ∀ A, ¬ Near E q m j A) : balance (weight E) q n ≤ unitAt n := by
  induction n with
  | zero => exact h.trans (unit_anti (Nat.zero_le _))
  | succ n ih =>
    have hb := ih fun j hj => hn j (hj.trans (Nat.le_succ _))
    rw [balance]
    split
    · have hl : unitAt (n+1) ≤ weight E n := (approximation E n).1
      linarith [unit_step n]
    rename_i ht
    apply le_of_not_gt
    intro bad
    obtain ⟨hl,A,ha,he⟩ := selected_prefix (E:=E) h n
    have hm : m < n+1 := lt_of_not_ge fun hg => bad.not_ge (hl.trans (h.trans (unit_anti hg)))
    have hf : n+1 ∉ A := fun hg => (Nat.lt_succ_self n).not_ge (ha _ hg).2
    apply hn (n+1) le_rfl (insert (n+1) A)
    refine ⟨mem_insert_self ..,fun d hd => ?_,?_,?_⟩
    · rcases mem_insert.mp hd with rfl|hd
      · exact ⟨hm,le_rfl⟩
      · exact ⟨(ha d hd).1,(ha d hd).2.trans (Nat.le_succ _)⟩
    all_goals
      unfold amount at he ⊢
      simp only [sum_insert hf,Nat.add_sub_cancel]
      linarith

theorem expanding (hp : 0 < q) (h : q ≤ unitAt m)
    (hn : ∀ j A, ¬ Near E q m j A) :
    ∃ D, {i | D i = true}.Infinite ∧ subsum E D = q := by
  have ha : q ≤ 2^0 := by simpa [unitAt] using h.trans (unit_anti (Nat.zero_le m))
  suffices hc : q ∉ exceptional E 0 0 by
    simpa using good_expansion E 0 0 q hp ha hc
  intro he
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp he
  have hs : scaled E 0 0 = weight E := by ext; simp [scaled]
  simp only [Set.mem_preimage,Set.mem_Ioc,hs,pow_zero] at hj
  have hb := survives (E:=E) (n:=j+1) h (fun a _ => hn a)
  rw [balance,ite_eq_right (not_lt.mpr hj.2)] at hb
  exact hj.1.not_ge hb

/-- Ordinary greedy search accepts an exact fit. -/
def greedy (u : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | j+1 => if u j ≤ greedy u x j then greedy u x j - u j else greedy u x j

theorem greedy_eq (E : ℕ → Bool) (q : ℝ) (n : ℕ) :
    greedy (weight E) q n = 0 ∨ greedy (weight E) q n = balance (weight E) q n := by
  induction n with
  | zero => exact Or.inr rfl
  | succ j ih =>
    rw [greedy,balance]
    rcases ih with ih|ih
    · rw [ih,ite_eq_right (not_le.mpr (pos E j))]
      exact Or.inl rfl
    rw [ih]
    rcases lt_trichotomy (weight E j) (balance (weight E) q j) with h|h|h
    · simp [h,h.le]
    · simp [h]
    · simp [h.not_ge,h.not_gt]

theorem greedy_bound (h : q ≤ unitAt m) (hn : ∀ j ≤ n, ∀ A, ¬ Near E q m j A) :
    greedy (weight E) q n ≤ ∑' j, weight E (j+n) := by
  apply le_trans (b:=unitAt n)
  · rcases greedy_eq E q n with he|he <;> rw [he]
    · exact (unit_pos _).le
    · exact survives h hn
  let f (j : ℕ) := (1/2:ℝ)^j * unitAt (n+1)
  have hs : Summable f := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right _
  have he : unitAt n = ∑' j, f j := by
    unfold f
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num), unit_step n]
    norm_num
  rw [he]
  apply hs.tsum_le_tsum _ ((summable_nat_add_iff n).mpr (conv E))
  intro j
  refine le_trans ?_ (approximation E (j+n)).1
  unfold f unitAt
  rw [div_pow,one_pow,add_assoc,pow_add]
  field_simp
  rw [pow_add,pow_succ,mul_assoc]

end FixedShifts
