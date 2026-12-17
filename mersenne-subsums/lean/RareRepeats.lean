module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RareRepeats
open Real Filter Topology

/-- The series starts at one. The formal term at zero vanishes. -/
def w (n : ℕ) : ℝ := 1 / (2^n - 1)

def digit (A : ℕ → Bool) (n : ℕ) : ℝ := if A n then w n else 0

def subsum (A : ℕ → Bool) : ℝ := ∑' n, digit A n

/-- A selects first copies and B selects second copies. The common cutoff is H.
The spacing of consecutive repeats is equivalently a bound for all later repeats. -/
def Covers (E : ℕ → Bool) (η : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℕ, ∀ m k : ℕ, 0 < (m : ℝ) / 2^k → (m : ℝ) / 2^k < ε →
    ∃ A B : ℕ → Bool, (m : ℝ) / 2^k = subsum A + subsum B ∧
      (∀ i, B i = true → A i = true) ∧
      ∀ i, H ≤ i → B i = true → E i = true ∧
        ∀ j, i < j → B j = true → (i : ℝ) ^ (1 + η) < (j : ℝ)

def count (E : ℕ → Bool) (n m : ℕ) : ℕ :=
  ((Finset.Ioc n m).filter (fun i => E i = true)).card

-- Proofs

private def q (n : ℕ) : ℝ := (1/2:ℝ)^n
private def R (n : ℕ) : ℝ := ∑' i, w (i+(n+1))
private def partialSum (A : ℕ → Bool) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), digit A i

private theorem qp (n : ℕ) : 0 < q n := by unfold q; positivity
private theorem qm {m n : ℕ} (h : m ≤ n) : q n ≤ q m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
private theorem qs (n : ℕ) : q (n+1) = q n / 2 := by unfold q;rw [pow_succ]; ring
private theorem qd (n : ℕ) : q (2*n) = q n ^ 2 := by unfold q;rw [mul_comm, pow_mul]
private theorem qi (n : ℕ) : q n = 1/(2:ℝ)^n := by simp [q]

private theorem two {n : ℕ} (h : 0 < n) : (2:ℝ) ≤ 2^n := by
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n from h)

private theorem wn (n : ℕ) : 0 ≤ w n :=
  div_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

private theorem wq {n : ℕ} (h : 0 < n) : w n ≤ 2 * q n := by
  have := two h
  unfold w
  rw [qi, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

private theorem step {n : ℕ} (h : 0 < n) : q n ^ 2 / 2 ≤ w n - 2 * w (n+1) := by
  have := two h
  have a : 0 < (2:ℝ)^n - 1 := by linarith
  have b : 0 < (2:ℝ)^n * 2 - 1 := by linarith
  unfold w
  rw [pow_succ (2:ℝ) n,qi]
  generalize (2:ℝ)^n = x at *
  field_simp
  nlinarith

private theorem conv : Summable w :=
  Summable.of_nonneg_of_le wn (fun n => show w n ≤ 2 * q n from by
    by_cases h : n = 0
    · simp [h,w,q]
    exact wq (Nat.pos_of_ne_zero h))
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 2)

private theorem rn (n : ℕ) : 0 ≤ R n := tsum_nonneg (fun _ => wn _)

private theorem splitR (n : ℕ) : R n = w (n+1) + R (n+1) := by
  unfold R
  rw [((summable_nat_add_iff _).mpr conv).tsum_eq_zero_add]
  simp only [zero_add, Nat.add_assoc, Nat.add_comm 1 (n+1)]

private theorem half (n : ℕ) : R n ≤ 2 * w (n+1) := by
  have h : ∀ i : ℕ, w (i+(n+1)) ≤ (1/2:ℝ)^i * w (n+1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add,pow_succ]
      have hs := step (show 0 < i+(n+1) by omega)
      nlinarith [sq_nonneg (q (i+(n+1)))]
  have ht := ((summable_nat_add_iff _).mpr conv).tsum_le_tsum h
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
  unfold R
  linarith

private theorem rq (n : ℕ) : R n ≤ 2 * q n := by
  have h := wq (show 0 < n+1 by omega)
  rw [qs] at h
  linarith [half n]

private theorem gap {n : ℕ} (h : 0 < n) : 5/8 * q n ^ 2 ≤ w n - R n := by
  have a := step (show 0 < n+1 by omega)
  rw [qs] at a
  linarith [step h,splitR n,half (n+1)]

private theorem dn (D : ℕ → Bool) (i : ℕ) : 0 ≤ digit D i := by
  unfold digit; split
  · exact wn i
  · exact le_rfl

private theorem dw (D : ℕ → Bool) (i : ℕ) : digit D i ≤ w i := by
  unfold digit; split
  · exact le_rfl
  · exact wn i

private theorem summ (D : ℕ → Bool) : Summable (digit D) :=
  Summable.of_nonneg_of_le (dn D) (dw D) conv

private theorem bounds (D : ℕ → Bool) (n : ℕ) :
    partialSum D n ≤ subsum D ∧ subsum D ≤ partialSum D n + R n := by
  unfold subsum partialSum
  rw [← (summ D).sum_add_tsum_nat_add (n+1)]
  exact ⟨le_add_of_nonneg_right (tsum_nonneg (fun _ => dn D _)), add_le_add le_rfl
    (((summable_nat_add_iff _).mpr (summ D)).tsum_le_tsum (fun _ => dw D _)
      ((summable_nat_add_iff _).mpr conv))⟩

private theorem nextP (A : ℕ → Bool) (n : ℕ) :
    partialSum A (n+1) = partialSum A n + digit A (n+1) := Finset.sum_range_succ _ _

private theorem zeroP (A : ℕ → Bool) : partialSum A 0 = 0 := by
  simp [partialSum,digit,w]

/-- The gap inside the cylinder of D cannot be filled by any other prefix. -/
private theorem bracket (D A : ℕ → Bool) (n : ℕ) :
    subsum A ≤ partialSum D n ∨ partialSum D n + R n ≤ subsum A ∨
      partialSum A n = partialSum D n := by
  induction n with
  | zero => exact Or.inr (Or.inr (by rw [zeroP,zeroP]))
  | succ n ih =>
    rw [nextP,nextP]
    rcases ih with h|h|h
    · exact Or.inl (h.trans (le_add_of_nonneg_right (dn _ _)))
    · right; left
      rw [splitR] at h
      linarith [dw D (n+1)]
    rw [h]
    have ha := bounds A (n+1)
    rw [nextP,h] at ha
    have cmp : R (n+1) ≤ w (n+1) := by
      linarith [gap (show 0 < n+1 by omega), sq_nonneg (q (n+1))]
    cases a : A (n+1) <;> cases d : D (n+1) <;>
      simp only [digit,a,d,Bool.false_eq_true,↓reduceIte] at ha ⊢
    · exact Or.inr (Or.inr trivial)
    · left; linarith
    · right; left; linarith
    · exact Or.inr (Or.inr trivial)

private theorem separate (D A : ℕ → Bool) (n : ℕ) :
    subsum A ≤ partialSum D n + R (n+1) ∨ partialSum D n + w (n+1) ≤ subsum A := by
  rcases bracket D A n with h|h|h
  · left; linarith [rn (n+1)]
  · right; linarith [splitR n,rn (n+1)]
  have ha := bounds A (n+1)
  rw [nextP,h] at ha
  by_cases a : A (n+1) = true
  · right; simpa [digit,a] using ha.1
  · left; simpa [digit,a] using ha.2

private theorem scale {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    ∃ n : ℕ, R n ≤ s/4 ∧ 3*(s^2/8192) ≤ w (n+1) - R (n+1) := by
  have ex : ∃ i, q i < s/16 := exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  have h := Nat.find_spec ex
  have p : Nat.find ex ≠ 0 := by
    intro e; rw [e] at h; simp [q] at h; linarith
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero p
  have g := le_of_not_gt (Nat.find_min ex (show n < Nat.find ex by omega))
  rw [e,qs] at h
  have b := gap (show 0 < n+1 by omega)
  rw [qs] at b
  refine ⟨n,by linarith [rq n],?_⟩
  have sq := pow_le_pow_left₀ (by positivity) g 2
  nlinarith

-- Target
/-- A closed subinterval of length s²/8192 stays that far from an arbitrary
translate of the complete set of ordinary Mersenne subsums. -/
theorem hole (a s u : ℝ) (hs : 0 < s) (hu : s ≤ 1) :
    ∃ b : ℝ, a ≤ b ∧ b + s^2/8192 ≤ a + s ∧
      ∀ x ∈ Set.Icc b (b+s^2/8192), ∀ A : ℕ → Bool, s^2/8192 ≤ |x - (u + subsum A)| := by
  have small : s^2/8192 ≤ s/16 := by nlinarith
  by_cases hit : ∃ D : ℕ → Bool, a+s/4 ≤ u+subsum D ∧ u+subsum D ≤ a+3*s/4
  · obtain ⟨D,lo,hi⟩ := hit
    obtain ⟨n,bound,width⟩ := scale hs hu
    have d := bounds D n
    have eq := splitR n
    have pos := rn (n+1)
    have sq := sq_nonneg s
    refine ⟨u+partialSum D n + R (n+1) + s^2/8192, by linarith, by linarith, ?_⟩
    rintro x ⟨l,r⟩ A
    rcases separate D A n with h|h
    · exact le_trans (by linarith : s^2/8192 ≤ x - (u + subsum A)) (le_abs_self _)
    · exact le_trans (by linarith : s^2/8192 ≤ -(x - (u + subsum A))) (neg_le_abs _)
  refine ⟨a+s/2,by linarith,by linarith,?_⟩
  rintro x ⟨l,r⟩ A
  by_contra! h
  rw [abs_lt] at h
  exact hit ⟨A,by linarith,by linarith⟩

/-- Each translate costs a squaring of the rescaled length. -/
private theorem nested (F : Finset ℕ) (a s : ℝ) (c : ℕ)
    (hl : 8192 * q c ≤ s) (hu : s ≤ 1) :
    ∃ b t : ℝ, a ≤ b ∧ b + t ≤ a + s ∧ 8192 * q (c * 2^F.card) ≤ t ∧
      ∀ x ∈ Set.Icc b (b+t), ∀ i ∈ F, ∀ A : ℕ → Bool, t ≤ |x - (w i + subsum A)| := by
  induction F using Finset.induction_on with
  | empty => exact ⟨a,s,le_rfl,le_rfl,by simpa using hl,by simp⟩
  | @insert i F hi ih =>
    obtain ⟨b,t,bl,bu,tl,avoid⟩ := ih
    have ht : 0 < t := by linarith [qp (c*2^F.card)]
    obtain ⟨v,vl,vu,holei⟩ := hole b t (w i) ht (by linarith)
    refine ⟨v,t^2/8192,by linarith,by linarith,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi,pow_succ',← mul_assoc, mul_comm c 2,mul_assoc,qd]
      nlinarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) (qp _).le) tl 2]
    intro x hx j hj A
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact holei x hx A
    · exact le_trans (by linarith : t^2/8192 ≤ t)
        (avoid x ⟨vl.trans hx.1,hx.2.trans vu⟩ j hj A)

private theorem dyadic (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    ∃ m k : ℕ, a < (m:ℝ)/2^k ∧ (m:ℝ)/2^k < a+t := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1/2:ℝ) < 1)
  change q k < t at hk
  rw [qi,div_lt_iff₀ (by positivity)] at hk
  refine ⟨⌊a * 2^k⌋₊+1,k,?_⟩
  push_cast
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  exact ⟨Nat.lt_floor_add_one _,by linarith [Nat.floor_le (show 0 ≤ a * 2^k by positivity)]⟩

private theorem decreasing {i j : ℕ} (hp : 0 < i) (h : i ≤ j) : w j ≤ w i := by
  have p := two hp
  exact one_div_le_one_div_of_le (by linarith : 0 < (2:ℝ)^i-1)
    (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) h) _)

private theorem late (n i : ℕ) (hn : 3 ≤ n) (hi : 2*n < i) :
    w i ≤ 17/32 * q n ^ 2 := by
  have h := decreasing (show 0 < 2*n+1 by omega) hi
  refine h.trans ?_
  rw [← qd, qi]
  unfold w
  rw [pow_succ, ← mul_div_assoc,div_le_div_iff₀ _ (by positivity)]
  · have g : (2:ℝ)^5 ≤ 2^(2*n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · linarith [two (show 0 < 2*n by omega)]

private theorem far {n T : ℕ} (ht : 2*n+7 ≤ T) : R T ≤ q n ^ 2 / 64 := by
  calc
    R T ≤ 2 * q (2*n+7) := (rq T).trans (by linarith [qm ht])
    _ = _ := by rw [← qd]; unfold q; rw [pow_add]; ring

private theorem below (A : ℕ → Bool) {n : ℕ} (h : subsum A < w n) :
    ∀ j, 0 < j → j ≤ n → A j ≠ true := by
  intro j hj hn a
  have hjle := (summ A).le_tsum j (fun z _ => dn A z)
  rw [show digit A j = w j by simp [digit,a]] at hjle
  exact h.not_ge ((decreasing hj hn).trans hjle)

private theorem none (A : ℕ → Bool) (n : ℕ)
    (h : ∀ j, 0 < j → j ≤ n → A j ≠ true) : partialSum A n = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  by_cases hz : j = 0
  · simp [hz,digit,w]
  simp [digit,h j (by omega) (by have := Finset.mem_range.mp hj; omega)]

private theorem capture {n T H : ℕ} (hn : 3 ≤ n) (hH : H ≤ n) (ht : 2*n+7 ≤ T)
    {η x : ℝ} (hp : 0 < η) (ht' : (T:ℝ) ≤ (n:ℝ)^(1+η)) (E A B : ℕ → Bool)
    (eq : x = subsum A + subsum B) (sub : ∀ i, B i = true → A i = true)
    (sp : ∀ i, H ≤ i → B i = true → E i = true ∧
      ∀ j, i < j → B j = true → (i:ℝ)^(1+η) < (j:ℝ))
    (left : R n + 9/16 * q n ^ 2 < x) (right : x < R n + 5/8 * q n ^ 2) :
    ∃ i ∈ (Finset.Ioc n (2*n)).filter (fun i => E i = true),
      |x - (w i + subsum A)| ≤ R T := by
  have nn : 0 ≤ subsum B := tsum_nonneg (dn B)
  have small : subsum A < w n := by linarith [gap (show 0 < n by omega)]
  have lo := below A small
  have ab : subsum A ≤ R n := by linarith [(bounds A n).2, none A n lo]
  have early : ∀ j, 0 < j → j ≤ n → B j ≠ true :=
    fun j hj h b => lo j hj h (sub j b)
  have pos : 0 < q n ^ 2 := pow_pos (qp n) _
  have ex : ∃ i, n < i ∧ B i = true := by
    by_contra! h
    have bz : subsum B = 0 := by
      unfold subsum
      rw [← tsum_zero (α:=ℝ) (β:=ℕ)]
      apply tsum_congr
      intro j
      by_cases hj : j = 0
      · simp [digit,hj,w]
      by_cases le : j ≤ n
      · simp [digit,early j (by omega) le]
      simp [digit,h j (by omega)]
    linarith
  let i := Nat.find ex
  have sel : n < i ∧ B i = true := Nat.find_spec ex
  obtain ⟨ie,after⟩ := sp i (by omega) sel.2
  have before : ∀ j, 0 < j → j < i → B j ≠ true := by
    intro j hj lt b
    by_cases h : j ≤ n
    · exact early j hj h b
    exact Nat.find_min ex lt ⟨by omega,b⟩
  have alone : ∀ j, 0 < j → j ≤ T → B j = true → j = i := by
    intro j hj h b
    rcases lt_trichotomy j i with l|e|g
    · exact (before j hj l b).elim
    · exact e
    have cmp := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ))
      (show (n:ℝ) ≤ i by exact_mod_cast sel.1.le) (by linarith : 0 ≤ 1+η)
    exact ((after j g b).not_ge (cmp.trans' ht' |>.trans' (by exact_mod_cast h))).elim
  have bound : subsum B ≤ w i + R T := by
    have h : partialSum B T ≤ w i := by
      by_cases hit : i ≤ T
      · unfold partialSum
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
        · exact dw _ _
        intro j hj hn'
        by_cases z : j = 0
        · simp [digit,z,w]
        have : B j ≠ true := fun b =>
          hn' (alone j (by omega) (by have := Finset.mem_range.mp hj;omega) b)
        simp [digit,this]
      · rw [none B T (fun j hj hj' => before j hj (by omega))]
        exact wn i
    exact (bounds B T).2.trans (add_le_add_left h _)
  have near : i ≤ 2*n := by
    by_contra! l
    linarith [late n i hn l,far ht]
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨sel.1,near⟩,ie⟩,?_⟩
  have wi : w i ≤ subsum B := by
    simpa [digit,sel.2,subsum] using (summ B).le_tsum i (fun z _ => dn B z)
  rw [abs_of_nonneg (by linarith)]
  linarith

private theorem finite_bound {η ε : ℝ} (hp : 0 < η) (E : ℕ → Bool) (H : ℕ)
    (cover : ∀ m k : ℕ, 0 < (m : ℝ) / 2^k → (m : ℝ) / 2^k < ε →
      ∃ A B : ℕ → Bool, (m : ℝ) / 2^k = subsum A + subsum B ∧
        (∀ i, B i = true → A i = true) ∧
        ∀ i, H ≤ i → B i = true → E i = true ∧
          ∀ j, i < j → B j = true → (i : ℝ) ^ (1 + η) < (j : ℝ))
    (n : ℕ) (hn : 3 ≤ n) (hH : H ≤ n) (he : 2*q n < ε)
    (big : (2:ℝ)*n+7 ≤ (n:ℝ)^(1+η)) :
    (n:ℝ)^(1+η) < ((2:ℝ)*n+17) * 2^(count E n (2*n)) := by
  let T := ⌊(n:ℝ)^(1+η)⌋₊
  have ht : 2*n+7 ≤ T := Nat.le_floor (by push_cast; exact big)
  have ht' : (T:ℝ) ≤ (n:ℝ)^(1+η) := Nat.floor_le (by positivity)
  let F := (Finset.Ioc n (2*n)).filter (fun i => E i = true)
  let a := R n + 9/16 * q n^2
  let s := q n^2/16
  have init : 8192 * q (2*n+17) ≤ s := by
    unfold s
    rw [← qd]; unfold q; rw [pow_add]; norm_num; exact le_of_eq (by ring)
  have small : s ≤ 1 := by
    have b := qm (show 0 ≤ n by omega)
    rw [show q 0 = 1 by simp [q]] at b
    unfold s; nlinarith [qp n]
  obtain ⟨b,t,bl,bu,tl,avoid⟩ := nested F a s (2*n+17) init small
  let u := (2*n+17)*2^F.card
  have pu : 0 < q u := qp _
  have pb : 0 < b := by
    have := rn n
    have := qp n
    exact lt_of_lt_of_le (by unfold a; positivity) bl
  have pt : 0 < t := by change 8192 * q u ≤ t at tl; linarith
  obtain ⟨m,k,ml,mr⟩ := dyadic b t pb pt
  have left : R n + 9/16 * q n^2 < (m:ℝ)/2^k := bl.trans_lt ml
  have right : (m:ℝ)/2^k < R n + 5/8 * q n^2 := by unfold a s at bu; linarith
  have me : (m:ℝ)/2^k < ε := by
    have h : 0 < n := by omega
    linarith [gap h,wq h]
  obtain ⟨A,B,eq,sub,sp⟩ := cover m k (pb.trans ml) me
  obtain ⟨i,hi,dist⟩ := capture hn hH ht hp ht' E A B eq sub sp left right
  have le : t ≤ R T := (avoid _ ⟨ml.le,mr.le⟩ i hi A).trans dist
  have less : T < u := by
    by_contra! h
    change 8192 * q u ≤ t at tl
    linarith [qm h,rq T]
  have lt : (n:ℝ)^(1+η) < (u:ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (show T+1 ≤ u from less))
  unfold u at lt
  push_cast at lt
  exact lt

private theorem logarithms {η δ : ℝ} {n k : ℕ} (hn : 0 < (n:ℝ))
    (estimate : (n:ℝ)^(1+η) < ((2:ℝ)*n+17) * 2^k)
    (large : 17 ≤ (n:ℝ) * ((2:ℝ)^δ - 1)) :
    η * logb 2 n - 1 - δ ≤ (k:ℝ) := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have cmp : (n:ℝ)^η ≤ (2:ℝ)^(1+δ+(k:ℝ)) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_natCast, Real.rpow_one]
    rw [Real.rpow_add hn,Real.rpow_one] at estimate
    apply le_of_mul_le_mul_left _ hn
    calc
      (n:ℝ) * (n:ℝ)^η ≤ _ := estimate.le
      _ ≤ (n:ℝ) * (2 * (2:ℝ)^δ) * 2^k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      _ = _ := by ring
  have h := Real.logb_le_logb_of_le h2 (by positivity) cmp
  have eq : logb 2 ((n:ℝ)^η) = logb 2 n * η := by
    have id := Real.rpow_logb (show (0:ℝ) < 2 by norm_num) (by norm_num) hn
    rw [← Real.logb_rpow (x:=logb 2 n * η) (by norm_num : (0:ℝ) < 2) (by norm_num),
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),id]
  rw [eq,Real.logb_rpow (by norm_num) (by norm_num)] at h
  linarith

-- Target
/-- The local lower bound with arbitrarily small extra loss beyond one. -/
theorem local_bound (η : ℝ) (hp : 0 < η) (E : ℕ → Bool) (hc : Covers E η)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, η * logb 2 n - 1 - δ ≤ (count E n (2*n) : ℝ) := by
  obtain ⟨ε,he,H,cover⟩ := hc
  have decay : Tendsto q atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have grow := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pos : 0 < (2:ℝ)^δ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd)
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop H,
    decay.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)),
    grow.eventually (eventually_ge_atTop 9),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (17/((2:ℝ)^δ-1)))] with n hn hH small big large
  change (9:ℝ) ≤ (n:ℝ)^η at big
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  refine logarithms (by linarith) (finite_bound hp E H cover n hn hH (by linarith) ?_)
    ((div_le_iff₀ pos).mp large)
  rw [Real.rpow_add (by linarith : 0 < (n:ℝ)), Real.rpow_one]
  nlinarith

private theorem add_count (E : ℕ → Bool) {n m : ℕ} (h : n ≤ m) :
    count E 0 m = count E 0 n + count E n m := by
  unfold count
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) h, Finset.filter_union,
    Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro i a b
  exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp b).1).1.not_ge
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp a).1).2

private theorem shells {η : ℝ} (hp : 0 < η) (E : ℕ → Bool) (hc : Covers E η) :
    ∃ M : ℕ, ∀ m ≥ M, η / 2 * (m:ℝ)^2 - (2+η/2) * m - η/2 * (M:ℝ)^2 ≤
      (count E 0 (2^m):ℝ) := by
  have ev := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (local_bound η hp E hc 1 (by norm_num))
  obtain ⟨M,hM⟩ := eventually_atTop.mp ev
  refine ⟨M,?_⟩
  intro m hm
  induction m,hm using Nat.le_induction with
  | base =>
    have h : 0 ≤ (2+η/2) * (M:ℝ) := by positivity
    linarith [Nat.cast_nonneg (α:=ℝ) (count E 0 (2^M))]
  | succ m hm ih =>
    have h := hM m hm
    push_cast at h
    have e : logb 2 ((2:ℝ)^m) = (m:ℝ) := by
      rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [e] at h
    rw [pow_succ' (2:ℕ) m, add_count E (show 2^m ≤ 2*2^m by omega)]
    push_cast
    linarith

-- Target
/-- The common list needs a quadratic number of opportunities in log base two.
The coefficient of the linear error depends only on the spacing exponent. -/
theorem total_bound (η : ℝ) (hp : 0 < η) (E : ℕ → Bool) (hc : Covers E η) :
    ∀ᶠ X : ℝ in atTop,
      η / 2 * (logb 2 X)^2 - (3+3*η/2) * logb 2 X ≤ (count E 0 ⌊X⌋₊ : ℝ) := by
  obtain ⟨M,hM⟩ := shells hp E hc
  have lim := Real.tendsto_logb_atTop (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_gt_atTop 0, lim.eventually (eventually_ge_atTop (M:ℝ)),
    lim.eventually (eventually_ge_atTop (η/2 * (M:ℝ)^2))] with X hX hL he
  let m := ⌊logb 2 X⌋₊
  have g : M ≤ m := Nat.le_floor hL
  have ml : (m:ℝ) ≤ logb 2 X := Nat.floor_le ((Nat.cast_nonneg M).trans hL)
  have mu : logb 2 X < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have hx : 2^m ≤ ⌊X⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) hX).mp ml
  have mono : (count E 0 (2^m):ℝ) ≤ count E 0 ⌊X⌋₊ := by
    rw [add_count E hx]
    exact_mod_cast Nat.le_add_right _ _
  have sq : (logb 2 X)^2 ≤ (m:ℝ)^2 + 2 * logb 2 X := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr mu.le), Nat.cast_nonneg (α:=ℝ) m]
  linarith [hM m g,mul_le_mul_of_nonneg_left sq hp.le,
    mul_le_mul_of_nonneg_left ml hp.le]

end RareRepeats
