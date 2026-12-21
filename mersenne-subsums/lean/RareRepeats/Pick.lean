module

public import RareRepeats.WheelSmall

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Mesh
open Real Screen.Sieve
variable {P : Finset ℕ} {H Y V J A R : ℕ} {t : ℝ}

def bound (j : ℕ) : ℝ := 96 * exp 2000 * ((j:ℝ)+1)^161

structure Pick (H : ℕ) (P : Finset ℕ) (Y V J : ℕ) : Prop extends Align H P Y where
  few : ∀ j ∈ Ioc H J, ((Y+j).divisors.card:ℝ) ≤ bound j
  forced : ∀ j ∈ Icc 1 H, ∀ a ≤ V, a ∣ Y+j → a ∣ j ∨ (j = 4 ∧ ∃ p ∈ P, p ∣ a)

theorem Align.price (h : Align H P Y) {j : ℕ} (hj : H < j) :
    let g := (Y+j).gcd (wheel H P)
    Schedule.cap 1 j g * g.divisors.card ≤ bound j := by
  intro g
  have h1 : (g.divisors.card:ℝ) ≤ ((j:ℝ)+1)^3 := by
    have h2 : (g.divisors.card:ℝ) ≤ (j:ℝ)^3 := by
      exact_mod_cast (Nat.card_divisors_le_self g).trans (h.gcd_bound (h.high.trans_lt hj))
    exact h2.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  unfold Schedule.cap bound
  rw [Nat.cast_one, one_pow, mul_one, mul_assoc, ← pow_succ]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 9) (by positivity)).trans ?_
  rw [mul_assoc, ← pow_mul, ← pow_add]

theorem Primes.pick (h : Primes H P) (ht : 1 ≤ t) (hR : exp (65536*t) ≤ R)
    (hw : (wheel H P:ℝ) ≤ exp t) (hg : ((A+R+J:ℕ):ℝ) ≤ exp (100000*t))
    (hl : H ≤ J) (hv : (H:ℝ)^2 * log V ≤ t) :
    ∃ Y ∈ Ico A (A+R), Pick H P Y V J := by
  let S : Schedule :=
    ⟨t,R,wheel H P,1,{0},J,fun _ j => A+j,ht,hR,h.wpos,hw,by simp,by decide⟩
  obtain ⟨b,hb⟩ := h.arrange
  let a := b + (wheel H P - 1)*A
  have ha : a+A ≡ b [MOD wheel H P] := by
    have he : a+A = b + wheel H P*A := by
      unfold a
      rw [Nat.sub_mul,one_mul,Nat.add_assoc,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h.wpos)]
    rw [he]
    simp
  have hy : ∀ i ∈ S.rows, ∀ j ∈ Icc 1 S.H, ∀ n ∈ (S.sample a).pool,
      ((n+S.s i j:ℕ):ℝ) ≤ exp (100000*S.t) := by
    intro i _ j hj n hn
    have hn' : n < R := ((S.sample a).mem.mp hn).1
    have hj' : j ≤ J := (mem_Icc.mp hj).2
    exact le_trans (Nat.cast_le.mpr (show n+(A+j) ≤ A+R+J by omega)) hg
  obtain ⟨m,hm,he⟩ := (S.excess a hy).avoid (by norm_num)
  have hm' : m < R := ((S.sample a).mem.mp hm).1
  have hm'' : m ≡ a [MOD wheel H P] := ((S.sample a).mem.mp hm).2.1
  have hal := hb.move ((hm''.add_right A).trans ha)
  have hrow : 0 ∈ S.rows := mem_singleton_self _
  refine ⟨m+A,mem_Ico.mpr ⟨by omega,by omega⟩,hal,?_,?_⟩
  · intro j hj
    obtain ⟨hj1,hj2⟩ := mem_Ioc.mp hj
    have hh := S.load hm he hrow (mem_Icc.mpr ⟨show 1 ≤ j by omega,hj2⟩)
    have eq := ((S.sample a).gcd_at hm (S.s 0 j))
    dsimp only at hh
    change (m+S.s 0 j).gcd S.W = (a+S.s 0 j).gcd S.W at eq
    rw [← eq] at hh
    rw [add_assoc]
    exact hh.trans (by simpa only [add_assoc] using hal.price hj1)
  intro j hj u hu hd
  apply hal.small hj hd
  intro p hp hpu
  by_contra hn
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  rw [add_assoc] at hd
  rcases S.restriction hm hrow (mem_Icc.mpr ⟨hj1,hj2.trans hl⟩) hp (hpu.trans hd) hn with h1|h1
  · change p ≤ 2*(1*j) at h1
    exact hn (dvd_mul_of_dvd_left ((show p ∣ F H from Nat.dvd_factorial hp.pos (by omega)).trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
  change t/((1:ℕ)*(j:ℝ))^2 < log p at h1
  rw [Nat.cast_one,one_mul] at h1
  have hpos : 0 < u := Nat.pos_of_dvd_of_pos hd (by omega)
  have hpv := (Nat.le_of_dvd hpos hpu).trans hu
  have hu' := log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p) (Nat.cast_le.mpr hpv)
  have hx := (div_lt_iff₀ (by positivity)).mp (h1.trans_le hu')
  have hw' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hj2 : (j:ℝ) ≤ H) 2)
    (log_nonneg (show (1:ℝ) ≤ V by exact_mod_cast hp.one_le.trans hpv))
  linarith only [hx,hw',hv]

end Mesh
end RareRepeats
