module

public import FormPrimes.Power.Loud
public import FormPrimes.Power.Barriers

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

variable {P S : Finset ℕ} {Z ρ B C : ℝ} {G n d s : ℕ}

def Marker (P : Finset ℕ) (Q : ℕ) (L ρ : ℝ) : Prop :=
  ∀ x : Tone, ∀ d : ℕ, 1 < d → d ∣ Q → d ∣ x.level →
    (x.level:ℝ) ≤ max L ((d:ℝ)^2) → bias P x ≤ ρ

theorem grid_pos (hp : S ⊆ window Z) (n : ℕ) : 0 < grid S n :=
  prod_pos fun _ h => pow_pos (inWindow (hp h)).1.pos _

theorem grid_bound (hp : S ⊆ window Z) (hz : 2 ≤ Z) (n : ℕ) :
    (grid S n:ℝ) ≤ Z^(2*n*S.card) := by
  unfold grid
  rw [Nat.cast_prod,pow_mul _ (2*n),← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p h => ?_
  rw [Nat.cast_pow,pow_mul]
  exact pow_le_pow_left₀ (by positivity) ((inWindow (hp h)).2.2.trans
    (by nlinarith)) _

theorem part_bound (hp : S ⊆ window Z) (hz : 2 ≤ Z) (x : Tone)
    (hd : d ∣ grid S n) (hf : d ∣ x.level) :
    (d:ℝ) ≤ Z^(2*n*(S.filter fun p => p ∣ x.level).card) := by
  let T := S.filter fun p => p ∣ x.level
  have hT : T ⊆ S := filter_subset ..
  have hh : Nat.Coprime d (grid (S \ T) n) := by
    refine Nat.coprime_prod_right_iff.mpr fun p h => ?_
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    exact (inWindow (hp h1)).1.coprime_pow_of_not_dvd
      (fun he => h2 (mem_filter.mpr ⟨h1,he.trans hf⟩))
  have hv : d ∣ grid T n := hh.dvd_of_dvd_mul_left (by
    unfold grid; rw [prod_sdiff hT]; exact hd)
  refine le_trans ?_ (grid_bound (hT.trans hp) hz n)
  exact_mod_cast Nat.le_of_dvd (grid_pos (hT.trans hp) n) hv

theorem LargeSieve.marker (H : LargeSieve C) (hc : 1 ≤ C)
    (hp : P ⊆ window Z) (hz : 2 ≤ Z) (hr : 0 < ρ) (hg : 4*n ≤ G)
    (hB : 1 ≤ B)
    (hcost : 2*C * (2*Z*(2*G*s)/P.card)^(2*G) ≤ B/4 * ρ^(2*(2*G)))
    (hP : (s:ℝ) + 2 * (s+1) * (↑(G*s) : ℝ) * B < P.card) :
    ∃ S ⊆ P, S.card = s ∧ Marker P (grid S n) (Z^G) ρ := by
  have hZ : 1 < Z := by linarith
  have hb := zero_le_one.trans hB
  have hp' : P.Nonempty := card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < P.card from lt_of_le_of_lt (by positivity) hP))
  let E (x : Tone) := P.filter fun p => p ∣ x.level
  have he (j) (hj : j ∈ Icc 1 s) (x) (hx : x ∈ loud P Z ρ G j) :
      (E x).card ≤ G*s := by
    have hl := (in_pool (by positivity)).mp (mem_filter.mp hx).1
    exact (budget_prime hp hZ x.pos hl).trans (Nat.mul_le_mul_left _ (mem_Icc.mp hj).2)
  obtain ⟨S,hs,hc',ha⟩ := barriers (loud P Z ρ G) E hB
    (fun _ h => H.population hc hp' hp hZ hr h hcost) he hP
  refine ⟨S,hs,hc',fun x d hd hd' hf hu => ?_⟩
  let j := (S ∩ E x).card
  have hj : (d:ℝ) ≤ Z^(2*n*j) := by
    have ht : S ∩ E x = S.filter fun p => p ∣ x.level := by
      ext p
      simp only [E,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs h.1,h.2⟩⟩
    unfold j
    rw [ht]
    exact part_bound (hs.trans hp) hz x hd' hf
  have hj' : 1 ≤ j := by
    by_contra! h
    rw [show j = 0 by omega,mul_zero,pow_zero] at hj
    exact (show (1:ℝ) < d by exact_mod_cast hd).not_ge hj
  have hx : (x.level:ℝ) ≤ Z^(G*j) := by
    refine hu.trans (max_le (pow_le_pow_right₀ hZ.le (Nat.le_mul_of_pos_right _ hj')) ?_)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2).trans ?_
    rw [← pow_mul,show 2*n*j*2 = 4*n*j by ring]
    exact pow_le_pow_right₀ hZ.le (Nat.mul_le_mul_right j hg)
  by_contra! h
  have hjm := mem_Icc.mpr (show 1 ≤ j ∧ j ≤ s from
    ⟨hj',(card_le_card inter_subset_left).trans_eq hc'⟩)
  exact (lt_irrefl j) (ha j hjm x (mem_filter.mpr ⟨(in_pool (by positivity)).mpr hx,h⟩))

end PowerClasses
