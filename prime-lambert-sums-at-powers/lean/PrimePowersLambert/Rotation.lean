module

public import PrimePowersLambert.Masks
public import PrimePowersLambert.Criterion

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def rotated (d : ℕ) (a : ℕ → ℕ → ℤ) (p k : ℕ) : ℤ :=
  ∑ i ∈ range d, mask d d (a i) p (k+p*i)

theorem regular_rotated (d : ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hd : 0 < d)
    (hw : ∀ i < d, ∀ p, Nat.Prime p → |(a i p:ℝ)| ≤ J) :
    Regular (d*d) (d*(|J|+1)+1) (rotated d a) := by
  have hm : ∀ i ∈ range d, Regular (d*d) (|J|+1) (mask d d (a i)) :=
    fun i hi => mask_period _ _ _ _ hd (dvd_refl _) (hw i (mem_range.mp hi))
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro p k
    rw [rotated,Int.cast_sum]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (s := range d) fun i hi => (hm i hi).2.2.1 p (k+p*i)).trans
    rw [sum_const,card_range,nsmul_eq_mul];linarith
  intro p i k h
  exact sum_congr rfl fun j hj => (hm j hj).2.2.2 p _ _ (h.add_right _)

theorem rotation_detects (d p : ℕ) (a : ℕ → ℕ → ℤ) (hp : Nat.Prime p) :
    active (rotated d a) p ↔ ∃ i < d, a i p ≠ 0 := by
  constructor
  · rintro ⟨_,k,hk⟩
    by_contra h
    apply hk;unfold rotated
    apply sum_eq_zero
    intro i hi
    have hz : a i p = 0 := by by_contra hn;exact h ⟨i,mem_range.mp hi,hn⟩
    simp [mask,primePart,hz]
  rintro ⟨i,hi,hne⟩
  refine ⟨hp,p*(d-i),?_⟩
  have hv : ∀ j, p ∣ p*(d-i)+p*j := fun j => dvd_add (dvd_mul_right ..) (dvd_mul_right ..)
  have hh : ∀ j < d, d*p ∣ p*(d-i)+p*j ↔ i = j := by
    intro j hj
    rw [← mul_add,mul_comm d p]
    constructor
    · intro h
      have ht := Nat.dvd_of_mul_dvd_mul_left hp.pos h
      have he := Nat.modEq_zero_iff_dvd.mpr ht
      have hm := he.add_right i
      rw [show d-i+j+i=j+d by omega,zero_add] at hm
      simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using hm.symm
    rintro rfl
    rw [Nat.sub_add_cancel hi.le]
  rw [rotated,sum_eq_single_of_mem i (mem_range.mpr hi),
    mask_at _ _ _ _ _ (dvd_refl _) hp (hv i),ite_eq_left ((hh i hi).mpr rfl)]
  · exact hne
  intro j hj hne'
  rw [mask_at _ _ _ _ _ (dvd_refl _) hp (hv j),
    ite_eq_right (mt (hh j (mem_range.mp hj)).mp (Ne.symm hne'))]

theorem rotated_component (b d p : ℕ) (a : ℕ → ℕ → ℤ) (hb : 2 ≤ b)
    (hd : 0 < d) :
    component (b:ℝ)⁻¹ (rotated d a) 0 p =
      (∑ i ∈ range d, (primePart (a i) p:ℝ)*((b:ℝ)^p)^i) / ((b:ℝ)^(d*p)-1) := by
  by_cases hp : p.Prime
  · obtain ⟨hr,hr',_⟩ := base b hb
    let f := fun i k => (a i p:ℝ)*ray (b:ℝ)⁻¹ (d*p) (p*i) k
    have hf : ∀ i ∈ range d, Summable (f i) := fun i _ =>
      (ray_converges _ _ _ hr (by linarith)).mul_left _
    have he : ∀ k, entry (b:ℝ)⁻¹ (rotated d a) 0 k p = ∑ i ∈ range d, f i k := by
      intro k
      simp only [entry,zero_add]
      by_cases hk : p ∣ k+1
      · rw [ite_eq_left (Nat.mem_primeFactors.mpr ⟨hp,hk,by omega⟩),rotated,Int.cast_sum,sum_mul]
        apply sum_congr rfl
        intro i _
        have hv := dvd_add hk (dvd_mul_right p i)
        unfold f ray
        rw [mask_at _ _ _ _ _ (dvd_refl _) hp hv,add_comm (k+1) (p*i)]
        split <;> simp
      rw [ite_eq_right (fun h => hk (Nat.dvd_of_mem_primeFactors h))]
      symm;apply sum_eq_zero
      intro i _
      have hv : ¬ d*p ∣ p*i+(k+1) := fun h =>
        hk ((Nat.dvd_add_right (dvd_mul_right p i)).mp ((dvd_mul_left p d).trans h))
      simp [f,ray,hv]
    rw [component,funext he,Summable.tsum_finsetSum hf,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl;intro i hi
    have hlt : p*i < d*p := by rw [mul_comm d];exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hp.pos
    unfold f
    rw [tsum_mul_left,ray_sum b _ _ hb (Nat.mul_pos hd hp.pos),SparseLambert.kernel,
      Nat.mod_eq_of_lt hlt,primePart,ite_eq_left hp,pow_mul,div_eq_mul_inv,mul_assoc]
  rw [absent _ _ _ _ (fun h => hp h.1)]
  simp [primePart,hp]

theorem rational_numerators (b d : ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b) (hd : 0 < d)
    (hw : ∀ i < d, ∀ p, Nat.Prime p → |(a i p:ℝ)| ≤ J) :
    (∃ q : ℚ, numerators b d a = q) ↔ stops (range d) a := by
  have hc := regular_rotated _ _ _ hd hw
  obtain ⟨hr,hr',_⟩ := base b hb
  have he : numerators b d a = tail (b:ℝ)⁻¹ (rotated d a) 0 := by
    rw [expansion _ _ _ _ hc hr (by linarith)]
    exact tsum_congr fun p => (rotated_component b d p a hb hd).symm
  rw [he,periodic_criterion _ b _ _ hc hb]
  constructor
  · intro hf
    obtain ⟨N,hN⟩ := hf.bddAbove
    refine ⟨N,?_⟩
    intro p h hp i hi
    by_contra hn
    exact h.not_ge (hN ((rotation_detects _ _ _ hp).mpr ⟨i,mem_range.mp hi,hn⟩))
  rintro ⟨N,hN⟩
  apply (Set.finite_Iic N).subset
  intro p hp
  obtain ⟨i,hi,hn⟩ := (rotation_detects d p a hp.1).mp hp
  exact le_of_not_gt fun h => hn (hN p h hp.1 i (mem_range.mpr hi))

end PrimePowersLambert
