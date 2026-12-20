module

public import ReciprocalMass.Modulus

@[expose] public section
noncomputable section
namespace ReciprocalMass.Record
open Finset Real Filter Sieve
open scoped Classical Topology

variable {a : ℕ → ℤ} (r : Record a) {m i J H W D : ℕ}

theorem tracks_first (W m : ℕ) : Tracks W (r.t-m) (r.first m) :=
  fun j _ hn _ _ _ hv => (hn.add_right j).dvd_iff hv

theorem tracks_second (hm : 6*m < r.P) (i : ℕ) (hw : 0 < W) :
    ∃ b, Tracks W b (r.second m i) := by
  have hco : (part r.p W).Coprime (W/part r.p W) :=
    (Nat.coprime_ordCompl r.prime hw.ne').pow_left _
  obtain ⟨b,h₁,h₂⟩ := Nat.chineseRemainder hco (r.lift i-m) (r.t-m)
  refine ⟨b,?_⟩
  intro j n hn q k hq hv
  have ht := r.first_pos hm j
  have hu : 0 < r.lift i-m+j := by have := r.large_lift hm i; omega
  have he := (hq.pow_dvd_iff_le_factorization hw.ne').mp hv
  rw [hq.pow_dvd_iff_le_factorization (r.second_pos hm i j).ne',
    second,factor_replace r.prime ht]
  by_cases hp : q = r.p
  · subst q
    rw [ite_eq_left rfl,← hq.pow_dvd_iff_le_factorization hu.ne']
    exact ((hn.add_right j).dvd_iff hv).trans
      ((h₁.add_right j).dvd_iff (pow_dvd_pow _ he))
  have hdiv : q^k ∣ W / part r.p W := by
    rw [hq.pow_dvd_iff_le_factorization
      (Nat.div_pos (part_le hw) (part_pos ..)).ne',part,Nat.factorization_ordCompl]
    simpa [hp] using he
  rw [ite_eq_right hp,← hq.pow_dvd_iff_le_factorization ht.ne']
  exact ((hn.add_right j).dvd_iff hv).trans ((h₂.add_right j).dvd_iff hdiv)

def size := 8*(r.t+1)*(r.P+1)

theorem size_pos : 0 < r.size := by unfold size; positivity

theorem first_bound (m j : ℕ) : r.first m j ≤ r.size * (j+1)^3 := by
  have ht : r.first m j ≤ (r.t+1)*(j+1) := by
    unfold first
    nlinarith [Nat.sub_le r.t m]
  refine ht.trans (Nat.mul_le_mul ?_ (le_self_pow₀ (by omega) (by decide)))
  unfold size
  exact le_trans (show r.t+1 ≤ 8*(r.t+1) by omega)
    (Nat.le_mul_of_pos_right _ (by omega))

theorem second_bound (hm : 6*m < r.P) (hg : r.Good i H) {j : ℕ} (hj : j ≤ H) :
    r.second m i j ≤ r.size * (j+1)^3 := by
  by_cases h : 3*j < 3*m+r.P
  · by_cases hc : j = m
    · subst j
      rw [second,first,Nat.sub_add_cancel (r.large_t hm).le,
        Nat.sub_add_cancel (r.large_lift hm i).le,r.center_lift]
      exact (Nat.div_le_self ..).trans ((show r.t ≤ r.first m m by
        rw [first,Nat.sub_add_cancel (r.large_t hm).le]).trans (r.first_bound m m))
    rw [← r.near_eq hm i j hc h]
    exact r.first_bound m j
  have hu : r.lift i-m+j = r.lift i+(j-m) := by have := r.large_lift hm i; omega
  have hb := hg (j-m) (by omega) (by omega)
  have ht : r.first m j ≤ (r.t+1)*(j+1) := by
    unfold first
    nlinarith [Nat.sub_le r.t m]
  rw [second,replace,hu]
  refine (Nat.mul_le_mul ((Nat.div_le_self ..).trans ht) hb).trans ?_
  unfold size
  rw [show 8*(r.t+1)*(r.P+1)*(j+1)^3 =
    (r.t+1)*(j+1)*(8*(r.P+1)*(j+1)^2) by ring]
  gcongr <;> omega

theorem second_primes (hm : 6*m < r.P) (i : ℕ) {j : ℕ} (hj : r.t+j ≤ D)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ r.second m i j) : p ≤ D := by
  by_cases he : p = r.p
  · subst p
    exact (Nat.le_of_dvd r.pos r.divides).trans (by omega)
  have h₁ : p^1 ∣ r.second m i j := by simpa using hd
  rw [hp.pow_dvd_iff_le_factorization (r.second_pos hm i j).ne',second,
    factor_replace r.prime (r.first_pos hm j),ite_eq_right he,
    ← hp.pow_dvd_iff_le_factorization (r.first_pos hm j).ne',pow_one] at h₁
  exact (Nat.le_of_dvd (r.first_pos hm j) h₁).trans (by unfold first; omega)

end ReciprocalMass.Record
