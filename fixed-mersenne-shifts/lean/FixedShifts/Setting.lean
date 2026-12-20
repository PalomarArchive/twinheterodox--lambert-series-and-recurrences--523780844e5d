module
public import FixedShifts.Lists

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Filter Finset

structure Setting where
  R : ℕ → ℕ
  b : ℕ → ℕ
  distant : Tendsto R atTop atTop
  room : ∀ᶠ i in atTop, ∀ k ≤ R i, capacity k i (R i)
  past : ∀ k i, R i < 2*size k → ceilingExp i ≤ b k

theorem setting_exists : Nonempty Setting := by
  obtain ⟨R,_,h,_,hr⟩ := allowance_exists
  have ht (k : ℕ) := eventually_atTop.1 (h.eventually (eventually_ge_atTop (2*size k)))
  choose m hm using ht
  refine ⟨R,fun k => ceilingExp (m k),h,hr,fun k i hi => ?_⟩
  have : i < m k := lt_of_not_ge fun e => hi.not_ge (hm k i e)
  unfold ceilingExp
  omega

namespace Setting
variable (S : Setting)

def W (k : ℕ) := supply k (S.b k)

theorem modulus (k : ℕ) : Modulus (size k) (S.W k) := supply_modulus _ _

structure Ready (k i : ℕ) : Prop where
  large : 10 ≤ i
  slow : k ≤ i
  level : capacity k i (S.R i)
  small : S.W k ≤ i
  count : firstBound k ≤ i
  cheap : i^4 ≤ cut k i

theorem eventually_ready (k : ℕ) : ∀ᶠ i in atTop, S.Ready k i := by
  filter_upwards [S.room,S.distant.eventually (eventually_ge_atTop k),
    eventually_ge_atTop 10,eventually_ge_atTop k,eventually_ge_atTop (S.W k),
    eventually_ge_atTop (firstBound k),spare k 4] with i h hk hi he hw hb hp
  exact ⟨hi,he,h _ hk,hw,hb,
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans hp.le)⟩

variable {S} {k i U : ℕ}

theorem Ready.sz (h : S.Ready k i) : size k ≤ i := by
  have ha := h.level.1
  unfold denom at ha
  omega

theorem Ready.szcut (h : S.Ready k i) : size k ≤ cut k i := h.sz.trans h.level.2.1.le

theorem Ready.last (h : S.Ready k i) (a : Block k i (S.W k) U)
    {x : ℕ} (hx : x < size k) : U+x ≤ 2^ceilingExp i := by
  have hx' := hx.le.trans (h.szcut.trans ((cut_le h.level.1).trans (radius_limit _ _)))
  have hu := a.high
  exact (show U+x ≤ 2*limit k i by omega).trans (limit_ceiling h.slow)

theorem Ready.cost (h : S.Ready k i) (a : Block k i (S.W k) U) :
    #(bans k U) ≤ 3*i^3 := by
  refine (bans_count a (S.modulus k).pos).trans ?_
  have hw := h.small
  have hs := h.sz
  have hc := h.count
  rw [show i^3=i*(i*i) by ring]
  gcongr

def prohibited (S : Setting) (i : ℕ) (D : Finset ℕ) :=
  D ∪ (smooth (S.R i) (ceilingExp i)).image (·+1)

theorem Ready.afford (h : S.Ready k i) {D : Finset ℕ} (hd : #D ≤ i*(3*i^3)) :
    #(S.prohibited i D) ≤ (i+1)^(2*S.R i+10) := by
  unfold prohibited
  refine (card_union_le _ _).trans ((Nat.add_le_add hd
    (card_image_le.trans (smooth_allowance _ h.large))).trans ?_)
  have hi := h.large
  have ht : i*(3*i^3) ≤ (i+1)^5 := by
    calc
      _ = 3*i^4 := by ring
      _ ≤ (i+1)*(i+1)^4 := by gcongr <;> omega
      _ = _ := by ring
  have l : (i+1)^5 ≤ (i+1)^(2*S.R i+9) := Nat.pow_le_pow_right (by omega) (by omega)
  have u : (i+1)^(2*S.R i) ≤ (i+1)^(2*S.R i+9) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ _ (2*S.R i+9)]
  exact (Nat.add_le_add (ht.trans l) u).trans (by rw [← mul_two]; gcongr; omega)

theorem make {D : Finset ℕ} (hk : 2000 ≤ k) (h : S.Ready k i) (hd : #D ≤ i*(3*i^3)) :
    ∃ U, Block k i (S.W k) U ∧ Safe (cut k i) (size k) U (S.prohibited i D) :=
  sieve hk h.level (S.modulus k) h.small _ (h.afford hd)

end Setting
end FixedShifts.Screen
