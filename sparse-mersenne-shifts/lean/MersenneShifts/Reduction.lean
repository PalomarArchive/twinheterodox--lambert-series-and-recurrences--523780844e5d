module
public import MersenneShifts.Horizon
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

/-- The finite contradiction at the heart of Sections 8–11. -/
def Separation (R K₀ : ℕ) : Prop :=
  ∀ {K j H : ℕ}, K₀ ≤ K → 2^(4096*(4*K)*(4*K)) ≤ j → j ≤ 2^(20000*(4*K)*(4*K)) → H ≤ K*j →
    ∀ {x : ℝ} {A B : Word} {n l T U : ℕ}, Pair x j R (R+6) H A B n l T U → False

theorem escape_of_separation {R K₀ : ℕ} (hs : Separation R K₀) :
    ∃ N, Escape (R+6) N := by
  let b := K₀+2^32
  refine ⟨2^((256*b)*(256*b))+5, ?_⟩
  intro x u m hm hr hl hh
  have hm5 : 5 ≤ m := (Nat.le_add_left _ _).trans hm
  let d := (Nat.log 2 m).sqrt
  let K := d/256
  have hk : 256*b ≤ d := Nat.le_sqrt.mpr ((Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (show m ≠ 0 by omega)).mpr (by omega))
  have hkb : b ≤ K := (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mpr ((mul_comm b _).trans_le hk)
  have hk' : 2^32 ≤ K := (Nat.le_add_left _ _).trans hkb
  have hK : K₀ ≤ K := (Nat.le_add_right _ _).trans hkb
  have hd : d < 512*K := by have := Nat.lt_mul_div_succ d (by decide : 0 < 256); change d < 256*(K+1) at this; omega
  have hstep : 2^(4096*(4*K)*(4*K)) ≤ m := by
    apply le_trans _ (Nat.pow_log_le_self 2 (by omega : m ≠ 0))
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ (Nat.sqrt_le (Nat.log 2 m))
    rw [show 4096*(4*K)*(4*K) = (256*K)*(256*K) by ring]
    exact Nat.mul_self_le_mul_self (Nat.mul_div_le d 256)
  have hbound : 4*m ≤ 2^(20000*(4*K)*(4*K)) := by
    have hs : m < 2^((512*K)^2) := by
      apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).trans_le
      apply Nat.pow_le_pow_right (by decide)
      exact (Nat.lt_succ_sqrt' (Nat.log 2 m)).trans_le (Nat.pow_le_pow_left hd _)
    apply (Nat.mul_le_mul_left 4 hs.le).trans
    rw [show 4 * 2 ^ ((512*K)^2) = 2^(2+(512*K)^2) by rw [pow_add]; rfl]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [show K ≥ 1 by omega]
  by_contra! bad
  have ht : Trapped x u m (count u m+R+6) (K*m) := by
    intro v n hv _ hv' hc
    by_contra! h
    obtain ⟨h1,h2⟩ := horizon (show 2 ≤ m by omega) hk' hd h
    exact bad v n hv ⟨h1,h2,hv',by omega⟩
  obtain ⟨j,A,B,n,l,T,U,hj,hj',pair⟩ := trapped_pair (by omega) hr hl hh ht
  exact hs hK (show 2^(4096*(4*K)*(4*K)) ≤ j by omega) (by omega) (Nat.mul_le_mul_left K (show m ≤ j by omega)) pair

/-- The uniform conclusion, with the same threshold and constant for every target.
Only the finite separation argument is required as input here. -/
theorem reduce {R K₀ : ℕ} (hs : Separation R K₀) :
    ∃ B N : ℕ, ∀ x, (0 < x ∧ x ≤ tail 3) ∨ x = 1/2 →
      ∃ u : Word, Expansion x u ∧ (∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4) ∧
      (∀ i j : ℕ, i < j → 1 < u i → 1 < u j → 2*i ≤ j+2) ∧
      ∀ X ≥ N, (count u X:ℝ) ≤ 9*B*(Real.log X / Real.log (Real.log X)) := by
  obtain ⟨_,he⟩ := escape_of_separation hs
  exact from_advance (of_escape he)

end MersenneShifts.Stages
