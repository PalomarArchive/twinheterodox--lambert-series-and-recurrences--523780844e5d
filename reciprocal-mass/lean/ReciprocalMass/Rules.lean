module

public import ReciprocalMass.Bills
public import ReciprocalMass.LiftCost
public import ReciprocalMass.Scale

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Scale
open scoped Classical

def rest (W e : ℕ) := e / Nat.gcd e W
def dues (d : ℕ → ℕ) (J W e : ℕ) := charge d J (Nat.gcd e W) / (e:ℝ)

def Rough (Z v : ℕ) := 1 < v ∧ ∀ p ∈ v.primeFactors, Z < p

def rules (d : ℕ → ℕ) (J W e : ℕ) : Rules :=
  ((Icc 1 J).filter fun j => Nat.gcd e W ∣ d j).image (fun j => (j,rest W e))

def medium (J D Z : ℕ) : Rules := Icc 1 J ×ˢ band D Z

def sieve (d : ℕ → ℕ) (J W D Z : ℕ) (U : Finset ℕ) :=
  (U.biUnion (rules d J W)) ∪ medium J D Z

variable {J W D Z e Y L v : ℕ} {d : ℕ → ℕ} {U F : Finset ℕ} {t : ℝ}

theorem dues_nn (d : ℕ → ℕ) (J W e : ℕ) : 0 ≤ dues d J W e :=
  div_nonneg (charge_nn ..) (by positivity)

theorem rest_mul (W e : ℕ) : Nat.gcd e W * rest W e = e :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)

theorem rest_le (W e : ℕ) : rest W e ≤ e := Nat.div_le_self ..

theorem rest_dvd (W e : ℕ) : rest W e ∣ e := by
  exact ⟨Nat.gcd e W,by rw [mul_comm,rest_mul]⟩

theorem rule_cost (d : ℕ → ℕ) (J W e : ℕ) :
    ∑ f ∈ rules d J W e, 4/(f.2:ℝ) = 4 * dues d J W e := by
  by_cases he : e = 0
  · subst e
    simp [rules,rest,dues]
  have h₁ : 0 < Nat.gcd e W := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero he)
  have h₂ : 0 < rest W e :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he) (Nat.gcd_dvd_left ..)) h₁
  have hr : (Nat.gcd e W:ℝ) * rest W e = e := by exact_mod_cast rest_mul W e
  rw [rules,sum_image (by intro i _ j _ h; exact congrArg Prod.fst h)]
  simp only [dues,charge,count_mark,sum_const,nsmul_eq_mul]
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x *
    (#((Icc 1 J).filter fun j => Nat.gcd e W ∣ d j):ℝ)) hr]

theorem rule_price (h : Rough Z (rest W e)) (hz : 3 ≤ Z) (hy : (rest W e:ℝ) ≤ radius t)
    (hz' : exp (2*t) < (Z:ℝ)+1) (hj : 8*(J:ℝ) ≤ exp t)
    (S : Finset ℕ) (f : ℕ × ℕ) (hf : f ∈ rules d J W e) :
    exp (bill J (S ∩ f.2.primeFactors)) ≤ 2 ∧ 4 ≤ f.2 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  have hv := h.1
  constructor
  · refine large_bill hj (by exact Nat.zero_lt_of_lt hv) hy ?_ _
    intro p hp
    exact hz'.le.trans (by exact_mod_cast (h.2 p hp))
  · change 4 ≤ rest W e
    have hm := Nat.minFac_prime (show rest W e ≠ 1 by omega)
    have hu := h.2 _ (hm.mem_primeFactors (Nat.minFac_dvd _) (by omega))
    exact le_trans (by omega) (Nat.minFac_le (by omega))

theorem medium_fits (J D Z : ℕ) : Fits J Z (medium J D Z) (band D Z) := by
  intro f hf
  obtain ⟨hj,hp⟩ := mem_product.mp hf
  obtain ⟨hp',_,hy⟩ := mem_band.mp hp
  exact ⟨hj,hp'.pos,hy,by simpa only [hp'.primeFactors,singleton_subset_iff] using hp⟩

theorem sieve_fits (d : ℕ → ℕ) (J : ℕ) (hd : D ≤ Z) (hz : Z ≤ Y)
    (hu : ∀ e ∈ U, Rough Z (rest W e) ∧ e ≤ Y) :
    Fits J Y (sieve d J W D Z U) (band D Y) := by
  intro f hf
  rcases mem_union.mp hf with hl|hm
  · obtain ⟨e,he,hf'⟩ := mem_biUnion.mp hl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf'
    obtain ⟨⟨hr,hp⟩,hy⟩ := hu _ he
    have hv := Nat.zero_lt_of_lt hr
    have h₁ := (rest_le W e).trans hy
    refine ⟨(mem_filter.mp hj).1,hv,h₁,fun p hq => ?_⟩
    obtain ⟨hp',hdv,_⟩ := Nat.mem_primeFactors.mp hq
    exact mem_band.mpr ⟨hp',hd.trans_lt (hp p hq),(Nat.le_of_dvd hv hdv).trans h₁⟩
  obtain ⟨hj,hv,hy,hp⟩ := medium_fits J D Z f hm
  exact ⟨hj,hv,hy.trans hz,hp.trans (band_mono D hz)⟩

theorem sieve_mono (d : ℕ → ℕ) (J W D Z : ℕ) (h : F ⊆ U) :
    sieve d J W D Z F ⊆ sieve d J W D Z U :=
  union_subset_union (biUnion_subset_biUnion_of_subset_left _ h) (Subset.refl _)

theorem sieve_insert (d : ℕ → ℕ) (J W D Z e : ℕ) (U : Finset ℕ) :
    sieve d J W D Z (insert e U) = rules d J W e ∪ sieve d J W D Z U := by
  simp only [sieve,biUnion_insert,union_assoc]

end ReciprocalMass.Sieve
