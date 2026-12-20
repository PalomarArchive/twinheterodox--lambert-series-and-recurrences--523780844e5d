module

public import ReciprocalMass.Trials

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve.Window
open Finset Real Scale
open scoped Classical

variable (A : Window) {a b j v : ℕ} {s B : ℝ}

theorem confine (hb : b ≡ a [MOD A.W]) (hd : v ∣ b+j) (h₀ : 0 ≤ s) :
    A.hits a j v ≤ test A.R (Nat.lcm v A.W) b
      (avoid (skip (A.event (A.z-s)) (band A.D ⌊radius (A.z-s)⌋₊) v)) := by
  unfold hits count test
  apply sum_le_sum
  intro n _
  rw [avoid,mark_pair,mark_pair]
  apply mark_le
  rintro ⟨⟨hn,hf⟩,hv⟩
  have hm := (Nat.modEq_zero_iff_dvd.mpr hv).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
  have hv' : n ≡ b [MOD v] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl j) hm
  refine ⟨Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨hv',hn.trans hb.symm⟩,fun e he => ?_⟩
  exact hf e (A.event_mono (sub_le_self _ h₀) (mem_filter.mp he).1)

theorem hits_zero (h : ¬ ∃ b, b ≡ a [MOD A.W] ∧ v ∣ b+j) : A.hits a j v = 0 := by
  unfold hits count
  refine sum_eq_zero fun n _ => ?_
  rw [mark_pair]
  exact mark_no fun he => h ⟨n,he.1.1,he.2⟩

theorem one (a j : ℕ) (h₀ : 0 ≤ s) (hs : s ≤ A.t/4) (hv : 0 < v)
    (hu : (v:ℝ) ≤ radius (A.u-exp (-s))) (hb : A.gain v B)
    {g : ℝ} (hg : 0 ≤ g) (ha : ∀ n : ℕ, n ≡ a [MOD A.W] → (Nat.gcd (n+j) A.W:ℝ) ≤ g) :
    A.hits a j v ≤ A.base * (2*B*g) * exp (s/4) * unitMass v := by
  have hB := zero_le_one.trans hb.1
  have hx := A.base_pos
  by_cases he : ∃ b, b ≡ a [MOD A.W] ∧ v ∣ b+j
  · obtain ⟨b,he,hd⟩ := he
    have hl := Nat.lcm_pos hv A.pos
    have hl' : Nat.lcm v A.W ∣ A.W * v := by
      apply Nat.lcm_dvd <;> simp
    have hm : (Nat.lcm v A.W:ℝ) ≤ A.W * radius (A.u-exp (-s)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (A.W:ℝ)))
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos A.pos hv) hl'
    have hr := A.room hl h₀ hs hm
    refine (A.confine he hd h₀).trans ((A.reduced b h₀ hs hv hl hr hl' hb).trans ?_)
    have hle : (Nat.gcd v A.W:ℝ) ≤ g := by
      refine le_trans ?_ (ha b he)
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ A.pos)
        (Nat.dvd_gcd ((Nat.gcd_dvd_left v A.W).trans hd) (Nat.gcd_dvd_right ..))
    have eq : (A.R:ℝ) / Nat.lcm v A.W = (A.R:ℝ) / A.W * Nat.gcd v A.W / v := by
      have h₁ : (Nat.gcd v A.W:ℝ) * Nat.lcm v A.W = v * (A.W:ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm v A.W
      have := A.Wpos
      field_simp
      nlinarith only [congrArg (fun x : ℝ => A.R*x) h₁]
    rw [eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
        (by positivity : (0:ℝ) ≤ 2*B)) hx.le) (exp_pos _).le)
          (show 0 ≤ unitMass v by unfold unitMass; positivity))
    unfold base unitMass
    exact le_of_eq (by ring)
  rw [A.hits_zero he,unitMass]
  positivity

theorem gain_rough (h : Rough A.Z v) (hv : (v:ℝ) ≤ radius A.t) :
    A.gain v 2 := by
  refine ⟨by norm_num,fun Y => large_bill A.few (Nat.zero_lt_of_lt h.1) hv ?_ _⟩
  intro p hp
  exact A.medium_low.le.trans (by exact_mod_cast h.2 p hp)

theorem gain_few (hd : 1 < A.D) (hd' : 60000*A.t ≤ A.D * log A.D)
    (hv : (#v.primeFactors:ℝ) ≤ 10*A.t) : A.gain v (exp (A.J/5)) :=
  ⟨one_le_exp (by positivity),fun _ => exp_le_exp.mpr (late_bill A.tpos hd hd' hv _ _)⟩

theorem gain_local (hv : v ∈ A.U) : A.gain v 2 := by
  obtain ⟨hr,hu⟩ := A.loc v hv
  have h₁ := A.gain_rough hr ((show (rest A.W v:ℝ) ≤ v by exact_mod_cast rest_le _ _).trans hu)
  refine ⟨h₁.1,fun Y => le_trans (exp_le_exp.mpr (bill_mono _ ?_)) (h₁.2 Y)⟩
  intro p hp
  obtain ⟨hp',hd⟩ := mem_inter.mp hp
  obtain ⟨hpr,hpv,_⟩ := Nat.mem_primeFactors.mp hd
  have hn := A.prime _ hpr (mem_band.mp hp').2.1
  refine mem_inter.mpr ⟨hp',hpr.mem_primeFactors ?_ (ne_of_gt (Nat.zero_lt_of_lt hr.1))⟩
  have hh : p ∣ Nat.gcd v A.W * rest A.W v := by rwa [rest_mul]
  exact (hpr.dvd_mul.mp hh).resolve_left
    fun h => hpr.coprime_iff_not_dvd.mp hn.symm (h.trans (Nat.gcd_dvd_right ..))

end ReciprocalMass.Sieve.Window
