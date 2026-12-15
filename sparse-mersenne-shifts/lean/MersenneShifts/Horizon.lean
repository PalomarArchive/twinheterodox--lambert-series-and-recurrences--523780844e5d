module
public import MersenneShifts.Chains
public import Mathlib.Data.Nat.Sqrt
@[expose] public section
open Filter Topology Real
noncomputable section
namespace MersenneShifts.Stages

theorem horizon {m : ℕ} (hm : 2 ≤ m) {K : ℕ} (hk : 2^32 ≤ K)
    (he : (Nat.log 2 m).sqrt < 512*K) {n : ℕ} (hn : K*m ≤ n) :
    m < n ∧ grows m n := by
  have hk1 : 1 < K := by omega
  have hm' : 0 < (m:ℝ) := by positivity
  have hk' : 0 < (K:ℝ) := by positivity
  have hl := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at hl
  have hbig : 16 ≤ log (K:ℝ) := by
    have h := log_le_log (show (0:ℝ) < 2^32 by norm_num)
      (show (2:ℝ)^32 ≤ K by exact_mod_cast hk)
    rw [log_pow] at h
    norm_num at h
    linarith
  have htwo := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hu : log (m:ℝ) ≤ ((512:ℝ)*K)^2 := by
    have h1 : m ≤ 2^((512*K)^2) := by
      apply le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
      apply Nat.pow_le_pow_right (by decide)
      have h2 := Nat.lt_succ_sqrt' (Nat.log 2 m)
      exact h2.trans_le (Nat.pow_le_pow_left (by omega) _)
    have h3 := log_le_log hm' (show (m:ℝ) ≤ 2^((512*K)^2) by exact_mod_cast h1)
    rw [log_pow] at h3
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_left htwo (sq_nonneg (512*(K:ℝ)))]
  have h4 := log_le_log (log_pos (show (1:ℝ) < m by exact_mod_cast hm)) hu
  rw [log_pow, log_mul (by norm_num) hk'.ne'] at h4
  have h9 : log (512:ℝ) ≤ 9 := by
    rw [show (512:ℝ) = 2^9 by norm_num,log_pow]
    norm_num
    linarith
  norm_num at h4
  have h5 := log_le_log (mul_pos hk' hm') (show (K:ℝ)*m ≤ n by exact_mod_cast hn)
  rw [log_mul hk'.ne' hm'.ne'] at h5
  exact ⟨by nlinarith,by unfold grows; linarith⟩

/-- Both continuations reach a long full block if all bounded-cost attempts fail.
On both sides the ordinary terms eligible for a trial have a common deadline. -/
structure Pair (x : ℝ) (j R C H : ℕ) (A B : Word) (n l T U : ℕ) : Prop where
  left : LongBlock x j R A n T
  right : LongBlock x (2*j-4) R B l U
  before : ∀ i < j, B i = A i
  first : A j = 1
  other : B j = 4
  early : Plain (replaceLast A j) B j (2*j-4)
  oldA : Ready x A j
  oldB : Ready x B (2*j-4)
  boundA : count A n + 1 ≤ count A j + C
  boundB : count B l + 1 ≤ count A j + C
  horizonA : n < H
  horizonB : l < H
  allA : ∀ t, j < t → t ≤ n → Eligible x A t → correction t < x-totalAt A t →
    ∃ z ≤ 2*H, ∃ w, Failed x (replaceLast A t) w t z
  allB : ∀ t, j < t → t ≤ l → Eligible x B t → correction t < x-totalAt B t →
    ∃ z ≤ 2*H, ∃ w, Failed x (replaceLast B t) w t z

theorem count_agree {v w : Word} {n m : ℕ} (h : agrees v w m) (hm : m ≤ n) :
    count v m ≤ count w n := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_range] at hi ⊢
  exact ⟨by omega,by rw [h i (by omega)]; exact hi.2⟩

theorem trapped_pair {x : ℝ} {u : Word} {m R K : ℕ} (hm : 5 ≤ m) (hr : Ready x u m)
    (hl : tail (m+1) < x - totalAt u m) (hh : x - totalAt u m ≤ ordinary (m+1))
    (bad : Trapped x u m (count u m+R+6) (K*m)) :
    ∃ j A B n l T U, 2*(m+1) ≤ j ∧ j+4 ≤ 4*(m+1) ∧ Pair x j R (R+6) (K*m) A B n l T U := by
  obtain ⟨j,v,w,hj,hj',hv,hw,hv1,hw4,hrv,hrw,hcv,hcw,hp⟩ := fork hr hm hl hh
  have hww : agrees u w m := fun i hi => (hw i (by omega)).trans (hv i hi)
  obtain ⟨A,n,T,ha,hea,hca⟩ := long_block bad hrv (by omega) (by omega) hv R (by omega)
  obtain ⟨B,l,U,hb,heb,hcb⟩ := long_block bad hrw (by omega) (by omega) hww R (by omega)
  have hn := ha.chain.size
  have hll := hb.chain.size
  have hcn : agrees u A m := fun i hi => (hea i (by omega)).trans (hv i hi)
  have hcl : agrees u B m := fun i hi => (heb i (by omega)).trans (hww i hi)
  have h1 := bad A n ha.chain.ready (by omega) hcn (by omega)
  have h2 := bad B l hb.chain.ready (by omega) hcl (by omega)
  have hcu := count_agree (w:=A) hcn (show m ≤ j by omega)
  refine ⟨j,A,B,n,l,T,U,hj,hj',ha,hb,?_,(hea _ le_rfl).trans hv1,
    (heb j (by omega)).trans hw4,?_,transfer hrv hea,transfer hrw heb,by omega,by omega,h1,h2,?_,?_⟩
  · intro i hi
    exact ((heb i (by omega)).trans (hw i hi)).trans (hea i hi.le).symm
  · refine ⟨fun i hi => ?_,fun i hi hi' => ?_⟩
    · rw [heb _ (by omega),hp.1 _ hi,replaceLast,replaceLast,hea _ hi]
    · rw [heb _ hi']; exact hp.2 i hi hi'
  · intro t ht ht' h hcost
    have := count_agree (v:=A) (w:=A) (fun _ _ => rfl) ht'
    exact trial bad h (by omega) hcn (by omega) (by omega) hcost
  · intro t ht ht' h hcost
    have := count_agree (v:=B) (w:=B) (fun _ _ => rfl) ht'
    exact trial bad h (by omega) hcl (by omega) (by omega) hcost

end MersenneShifts.Stages
