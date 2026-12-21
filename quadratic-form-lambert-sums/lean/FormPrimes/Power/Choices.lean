module

public import FormPrimes.Power.Settings

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings
open Draws Real
variable {s : Settings} {P S : Finset ℕ} {t M : ℕ}

theorem Space.hz (h : s.Space) : 1 < s.Z := one_lt_two.trans_le h.z

theorem Space.hJ (h : s.Space) : s.m ≤ s.J :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans h.many

theorem Supply.grid_size (g : s.Supply P S) (hp : P ⊆ window s.Z) (h : s.Space) :
    ((PowerClasses.grid S s.n):ℝ) ≤ s.Z^s.height := by
  dsimp [height]
  rw [← g.2.1]
  exact grid_bound (g.1.trans hp) h.z _

theorem cross (hp : P ⊆ window s.Z) (hs : S ⊆ P) (n : ℕ) :
    ∀ p ∈ P \ S, Nat.Coprime p (grid S n) := by
  intro p hh
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hh
  have pp := (inWindow (hp ha)).1
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (pp.coprime_iff_not_dvd.mpr (fun hd =>
    hb (((Nat.prime_dvd_prime_iff_eq pp (inWindow (hp (hs hq))).1).mp hd).symm ▸ hq))).pow_right _

theorem Supply.base (g : s.Supply P S) : s.floor ≤ ((P \ S).card:ℝ) := by
  exact (g.2.2 _ (Subset.refl _) ((card_le_card (show P \ (P \ S) ⊆ S from by
    intro p hp; simp only [mem_sdiff] at hp; tauto)).trans
    (g.2.1.le.trans (by unfold budget;omega)))).1

theorem Supply.secondary {C : ℝ} (g : s.Supply P S) (h : s.Space) (c : s.Loss C)
    (hp : P ⊆ window s.Z) (X : Match (P \ S) M s.d) {y : ℕ}
    (hy : y.Coprime (grid S s.n)) :
    ∃ v : ℕ, PrimeProduct P v ∧ y ≡ v [MOD grid S s.n] ∧ (v:ℝ) ≤ (2*s.Z)^s.w ∧
      ∀ p ∈ X.X ∪ X.Y, clearAt s.m s.J (s.n*s.J) s.H v p := by
  let U := X.X ∪ X.Y
  let T := (P \ S) \ U
  have hu : U ⊆ P \ S := union_subset X.left X.right
  have hu' : U.card ≤ 2*s.d := by
    apply (card_union_le ..).trans
    rw [X.lsize,X.rsize,two_mul]
  have hb : (P \ T).card ≤ s.budget := by
    have hs : P \ T ⊆ S ∪ U := by
      intro p hh
      simp only [T,mem_sdiff,mem_union] at hh ⊢
      tauto
    refine (card_le_card hs).trans ((card_union_le ..).trans ?_)
    unfold budget
    rw [g.2.1]
    omega
  obtain ⟨u⟩ := ((g.2.2 T sdiff_subset hb).2.1 y hy).2
  have ht : T ⊆ P := sdiff_subset.trans sdiff_subset
  have hw := ht.trans hp
  have hz := zero_lt_one.trans h.hz
  have hh : (U.card:ℝ) * Lines.cost s.J (s.n*s.J) s.H * s.B * 2 < √s.Z := by
    apply lt_of_le_of_lt _ c.spare
    have := c.positive
    have := Nat.cast_le (α:=ℝ) |>.mpr hu'
    push_cast at this
    gcongr
  obtain ⟨v,hv,hc⟩ := u.choose_v (hu.trans (sdiff_subset.trans hp))
    (fun p hh => cross hp g.1 _ p (hu hh)) c.vary hz c.positive.le h.hJ h.low
    (fun v _ p hh => avoids hw v (inWindow (hp (sdiff_subset (hu hh)))).1
      (fun he => (mem_sdiff.mp he).2 hh)) hh
  exact ⟨result v,(product hw v).up ht,(mem_filter.mp hv).2,(limits hw h.hz v).2,hc⟩

end Modular.Settings

end PowerClasses
