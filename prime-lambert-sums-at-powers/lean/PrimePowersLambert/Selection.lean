module

public import PrimePowersLambert.ResidueChange

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset SparseLambert

open scoped Classical

def indicator (c : ℕ → ℕ → ℤ) (p : ℕ) : ℤ := if active c p then 1 else 0

theorem indicator_mass (c : ℕ → ℕ → ℤ) : mass (indicator c) = cost c := by
  funext p
  by_cases hp : active c p <;> simp [mass,indicator,cost,hp]

theorem component_bound (D b : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hb : 2 ≤ b) (n p : ℕ) :
    |component (b:ℝ)⁻¹ c n p| ≤ J * term b (indicator c) n p := by
  obtain ⟨hr,hr',_⟩ := base b hb
  by_cases hp : active c p
  · have h : Summable (fun i => entry (b:ℝ)⁻¹ c n i p) :=
      (entries _ _ _ _ hc hr (by linarith) n).prod_symm.prod_factor p
    have he : Summable (fun i => ‖entry (b:ℝ)⁻¹ c n i p‖) := by
      simpa only [Real.norm_eq_abs] using h.abs
    rw [component,← Real.norm_eq_abs,term,indicator,ite_eq_left hp,Int.cast_one,one_mul,
      ← ray_sum b p n hb hp.1.pos,← tsum_mul_left]
    apply (norm_tsum_le_tsum_norm he).trans
    apply he.tsum_le_tsum _ ((ray_converges _ _ _ hr (by linarith)).mul_left _)
    intro i;rw [Real.norm_eq_abs];exact entry_bound _ _ _ _ hc hr n i p
  simp [absent _ _ _ _ hp,term,indicator,hp]

theorem truncate_components (D b : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hb : 2 ≤ b) (hs : Summable (cost c)) (n Z : ℕ) :
    |tail (b:ℝ)⁻¹ c n - ∑ p ∈ range Z, component (b:ℝ)⁻¹ c n p| ≤
    J * |series b (indicator c) n - ∑ p ∈ range Z, term b (indicator c) n p| := by
  obtain ⟨hr,hr',_⟩ := base b hb
  have h : Summable (component (b:ℝ)⁻¹ c n) :=
    (entries _ _ _ _ hc hr (by linarith) n).prod_symm.prod
  have h' := convergence b (indicator c) hb (by rwa [indicator_mass]) n
  rw [expansion _ _ _ _ hc hr (by linarith),← h.sum_add_tsum_nat_add Z,add_sub_cancel_left,
    series,← h'.sum_add_tsum_nat_add Z,add_sub_cancel_left,← Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) hc.2.1.le)
  have ht : Summable (fun i => ‖component (b:ℝ)⁻¹ c n (i+Z)‖) := by
    simpa only [Real.norm_eq_abs] using ((summable_nat_add_iff Z).mpr h).abs
  rw [← tsum_mul_left]
  apply (norm_tsum_le_tsum_norm ht).trans
  apply ht.tsum_le_tsum _ (((summable_nat_add_iff Z).mpr h').mul_left _)
  intro i;rw [Real.norm_eq_abs];exact component_bound _ _ _ _ hc hb n _

theorem prescription (D b p k : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hb : 2 ≤ b) (hs : Summable (cost c)) (hp : p.Prime) (hD : D < p)
    (h₀ : 2^20 ≤ p.sqrt) (hk : k ≤ p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Z > p, ∀ u ≤ k, ∃ n, D ∣ n ∧ p ∣ n+u ∧ (∀ q < Z, Nat.Prime q → q ≠ p → q ∣ n) ∧
      |tail (b:ℝ)⁻¹ c n - ∑ q ∈ range Z, component (b:ℝ)⁻¹ c n q| ≤ J*δ := by
  obtain ⟨L,hL,hl⟩ := uniform b p hb hp.pos h₀
  obtain ⟨Z,hZ,hz⟩ := small_tail (mass (indicator c)) L (δ/2) (by positivity) p
  have hd := hc.1
  have hM := Nat.factorial_pos Z
  refine ⟨Z,hZ,?_⟩
  intro u hu
  let C := corner 0 p (p-u) {p}
  obtain ⟨x,hx,hf⟩ := SparseLambert.simultaneous Z.factorial hM C
  have hi : ({p}:Finset ℕ) ⊆ p.primeFactors :=
    singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩)
  obtain ⟨n,hn,he⟩ := SparseLambert.sample (indicator c) b _ x Z hb (by rwa [indicator_mass]) hx (by omega)
    δ L hδ hL hz (fun g hg hg' => hl g x 0 (p-u) _ hi hg (by omega) (fit_down hf hg'))
  have hf' := fit_eq hf hn
  have hq : ∀ q < Z, Nat.Prime q → q ≠ p → q ∣ n := by
    intro q hq hq' hne
    have ha := hf' q 1 hq' (by rw [pow_one];exact Nat.dvd_factorial hq'.pos hq.le)
    apply Nat.modEq_zero_iff_dvd.mp
    simpa [C,corner,hne] using ha
  refine ⟨n,?_,?_,hq,(truncate_components _ _ _ _ hc hb hs n Z).trans
    (mul_le_mul_of_nonneg_left he hc.2.1.le)⟩
  · apply Nat.modEq_zero_iff_dvd.mp
    apply composite
    intro q j hprime hv
    by_cases hj : j=0
    · simp [hj,Nat.ModEq,Nat.mod_one]
    have hle := Nat.le_of_dvd hd ((dvd_pow_self q hj).trans hv)
    have ha := hf' q j hprime (hv.trans (Nat.dvd_factorial hd (by omega)))
    simpa [C,corner,show q ≠ p by omega] using ha
  have ha := hf' p 1 hp (by rw [pow_one];exact Nat.dvd_factorial hp.pos hZ.le)
  have hh : n ≡ p-u [MOD p] := by
    simpa [C,corner,Nat.div_self hp.pos,Nat.ModEq] using ha
  have hv := hh.add_right u
  rw [Nat.sub_add_cancel (hu.trans hk)] at hv
  exact (hv.dvd_iff (dvd_refl _)).mpr (dvd_refl _)

end PrimePowersLambert
