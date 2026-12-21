module

public import FormPrimes.Power.Draw

@[expose] public section
noncomputable section
namespace PowerClasses.Sieve
open Finset Real Filter
open scoped Classical Topology

def modulus (G : ℕ) := G.factorial ^ 2

theorem modulus_pos (G : ℕ) : 0 < modulus G := pow_pos (Nat.factorial_pos _) _

structure Route where
  d : ℕ → ℕ
  J : ℕ
  G : ℕ
  a : ℕ
  t : ℝ
  hj : 1 ≤ J
  ht : 1 ≤ t
  hw : (modulus G:ℝ) ≤ exp t
  depth : J ≤ length t
  room : 2*J ≤ G
  pos : ∀ j, 0 < d j
  fits : ∀ j ≤ J, d j ≤ G
  trace : Tracks (modulus G) a d

namespace Route
variable (U : Route) {n j p e : ℕ}

def sched : Schedule where
  t := U.t
  R := length U.t
  W := modulus U.G
  N := 1
  rows := {0}
  H := length U.t
  s := fun _ j => j
  ht := U.ht
  hR := length_lb _
  hw := modulus_pos _
  small := U.hw
  few := by simp
  pos := by decide

abbrev draw := U.sched.sample U.a
def cutoff := U.t/(U.J:ℝ)^2

theorem gcd_eq (hj : j ≤ U.J) : (U.a+j).gcd (modulus U.G) = U.d j :=
  U.trace.equal Nat.ModEq.rfl ((Nat.dvd_factorial (U.pos j) (U.fits j hj)).trans
    (dvd_pow_self _ (by decide : 2 ≠ 0)))

theorem on_path (hn : n ∈ U.draw.pool) (hj : j ≤ U.J) :
    (n+j).gcd (modulus U.G) = U.d j :=
  (U.draw.gcd_at hn j).trans (U.gcd_eq hj)

theorem fixed (hn : n ∈ U.draw.pool) (hj : j ≤ U.J) : U.d j ∣ n+j :=
  (U.on_path hn hj) ▸ Nat.gcd_dvd_left (n+j) (modulus U.G)

theorem outside (hn : n ∈ U.draw.pool) (hj : j ∈ Icc 1 U.J)
    (hp : Nat.Prime p) (hd : p ∣ (n+j)/U.d j) :
    ¬p ∣ modulus U.G ∧ U.cutoff < log p := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hm := (Nat.dvd_div_iff_mul_dvd (U.fixed hn hu)).mp hd
  rw [mul_comm] at hm
  have hf : ¬p ∣ U.G.factorial := by
    intro h
    have h1 : p*U.d j ∣ modulus U.G := by
      rw [modulus,sq]
      exact Nat.mul_dvd_mul h (Nat.dvd_factorial (U.pos j) (U.fits j hu))
    have h2 := Nat.dvd_gcd hm h1
    rw [U.on_path hn hu] at h2
    exact (lt_mul_of_one_lt_left (U.pos _) hp.one_lt).not_ge (Nat.le_of_dvd (U.pos _) h2)
  have hw : ¬p ∣ modulus U.G := fun h => hf (hp.dvd_of_dvd_pow h)
  refine ⟨hw,?_⟩
  have hh : j ∈ Icc 1 U.sched.H := mem_Icc.mpr ⟨hl,hu.trans U.depth⟩
  rcases U.sched.restriction hn (i:=0) (by simp [sched]) hh hp
      (dvd_trans (dvd_mul_right _ _) hm) hw with h|h
  · change p ≤ 2*(1*j) at h
    have := U.room
    exact (hf (Nat.dvd_factorial hp.pos (by omega))).elim
  have ht := U.ht
  have he : U.t/(j:ℝ)^2 < log p := by simpa [sched] using h
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by linarith) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _)) he

theorem chance (hj : j ∈ Icc 1 U.J) (e : ℕ) :
    U.draw.Loss (fun n => e ∣ n+j ∧ ¬e ∣ U.d j) (5*exp (-U.cutoff)) := by
  have hu := (mem_Icc.mp hj).2
  by_cases h : ∃ n ∈ U.draw.pool, e ∣ n+j ∧ ¬e ∣ U.d j
  · obtain ⟨k,hk,hd,he⟩ := h
    have hc : ¬Nat.Coprime e ((k+j)/U.d j) := by
      intro hc
      exact he (hc.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' (U.fixed hk hu)];exact hd))
    obtain ⟨p,hp,hpe,hp'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hw := (U.outside hk hj hp hp').1
    have ht : U.cutoff ≤ U.draw.t := div_le_self (by change 0 ≤ U.t; linarith [U.ht])
      (one_le_pow₀ (by exact_mod_cast U.hj))
    have hb := U.draw.escaped (s:=j) (p:=p) (g:=U.d j) (U.gcd_eq hu) ht
      (fun n hn hv => (U.outside hn hj hp (Nat.dvd_of_mem_primeFactors hv)).2)
    refine hb.mono ?_
    intro n hn hv
    have ha := U.fixed hn hu
    have hx : p ∣ U.d j*((n+j)/U.d j) := by
      rw [Nat.mul_div_cancel' ha]
      exact hpe.trans hv.1
    have hpw : ¬p ∣ U.d j := by
      intro hd'
      apply hw
      rw [← U.gcd_eq hu] at hd'
      exact hd'.trans (Nat.gcd_dvd_right ..)
    have hj' := (mem_Icc.mp hj).1
    exact Nat.mem_primeFactors.mpr ⟨hp,(hp.dvd_mul.mp hx).resolve_left hpw,
      (Nat.div_pos (Nat.le_of_dvd (by omega) ha) (U.pos _)).ne'⟩
  have hh : ∑ n ∈ U.draw.pool, mark (e ∣ n+j ∧ ¬e ∣ U.d j) = 0 :=
    sum_eq_zero fun n hn => mark_no (fun h' => h ⟨n,hn,h'⟩)
  exact hh.le.trans (mul_nonneg U.draw.base_nn (by positivity))

theorem choose (E : Finset ℕ) (hc : U.J*(E.card*(5*exp (-U.cutoff))) ≤ 1/8) :
    ∃ n ∈ U.draw.pool, ¬U.sched.Excess U.a n ∧
      ∀ j ∈ Icc 1 U.J, ∀ e ∈ E, e ∣ n+j → e ∣ U.d j := by
  have hz : U.draw.Loss (fun n => ∃ j ∈ Icc 1 U.J, ∃ e ∈ E, e ∣ n+j ∧ ¬e ∣ U.d j)
      (U.J*(E.card*(5*exp (-U.cutoff)))) := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
      Sample.loss_list (S:=Icc 1 U.J) (fun j hj =>
        Sample.loss_list (S:=E) (fun e _ => U.chance hj e))
  have hy := U.sched.excess U.a (by
    intro i _ j hj n hn
    have h1 : j ≤ length U.t := (mem_Icc.mp hj).2
    have h2 : n < length U.t := (U.draw.mem.mp hn).1
    refine le_trans ?_ (length_ub U.ht)
    change ((n+j:ℕ):ℝ) ≤ _
    exact_mod_cast (by omega : n+j ≤ 4*length U.t))
  obtain ⟨n,hn,he⟩ := (hy.union (hz.weaken hc)).avoid (by norm_num)
  exact ⟨n,hn,fun h => he (.inl h),fun j hj e hv hd => by_contra fun hh =>
    he (.inr ⟨j,hj,e,hv,hd,hh⟩)⟩

end Route
end PowerClasses.Sieve
