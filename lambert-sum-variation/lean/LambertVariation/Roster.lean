module

public import LambertVariation.Geometry

@[expose] public section
noncomputable section
namespace LambertVariation.Mirror
open Finset Real Filter Congruence
open scoped Classical

variable {K H j N Q : ℕ} {y : ℝ}

structure Roster (N K H Q : ℕ) (y : ℝ) where
  tab : Labels K H
  rows : tab.rows = range N
  prime : ∀ i, (tab.p i).Prime
  low : ∀ i, exp (8*y) < tab.p i
  high : ∀ i, (tab.p i:ℝ) ≤ exp (10*y)
  gap : ∀ i m, (tab.p i:ℝ) ≤ tab.p m+exp (5*y)
  modQ : ∀ i m, tab.p i ≡ tab.p m [MOD Q]
  aligned : ∀ i, Q ∣ tab.base i
  small : ∀ i, (tab.base i:ℝ) ≤ 2*exp (5*y)
  few : ∀ j ∈ Icc 1 K, (K+1)^8*(tab.rows.image (fun i => tab.s i j)).card ≤ N

namespace Line
variable {G : Grid K H N} (D : Mesh.Progression G.pat Q y)

theorem injective : Function.Injective D.p := by
  intro i m he
  have h := congrArg (Nat.cast (R:=ℤ)) he
  rw [D.affine,D.affine,add_right_inj,mul_right_inj' D.ne] at h
  exact G.pat.inj (by exact_mod_cast h)

theorem align (i : Fin N) : Q ∣ c D i := by
  have hh := equation D i 0
  simp only [Nat.cast_zero,zero_mul,add_zero,Grid.z,zero_add] at hh
  have hq : Q ∣ D.Δ.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr D.step
  suffices (Q:ℤ) ∣ (c D i:ℤ) by exact_mod_cast this
  rw [hh]
  exact dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast hq) _) (dvd_mul_of_dvd_left D.step _)

theorem aligned (i m : Fin N) : D.p i ≡ D.p m [MOD Q] := by
  rw [Nat.modEq_iff_dvd,D.affine,D.affine,add_sub_add_left_eq_sub]
  exact dvd_sub (dvd_mul_of_dvd_left D.step _) (dvd_mul_of_dvd_left D.step _)

include D in
theorem tabulate (hy : 1 ≤ y) (hc : (G.cap:ℝ) ≤ exp y) (hh : (H:ℝ) ≤ exp y) :
    Nonempty (Roster N K H Q y) := by
  have hl (i : Fin N) : H < D.p i := by
    exact_mod_cast (hh.trans (exp_le_exp.mpr (by linarith))).trans_lt (D.lower i)
  have hn {j : ℕ} (i m k : Fin N) (hj : j ≤ H) :
      c D i+j*D.p i ≤ c D m+j*D.p m + (D.p k-1) := by
    have he := (exp_le_exp.mpr (show 5*y ≤ 8*y by linarith)).trans_lt (D.lower k)
    have ht := (distance D hc i m hj).trans_lt (add_lt_add_right he _)
    have hu : c D i+j*D.p i < c D m+j*D.p m + D.p k := by exact_mod_cast ht
    omega
  let T : Labels K H := {
    rows := range N
    p := D.p ∘ G.index
    base := c D ∘ G.index
    pos := fun i _ => (D.prime _).pos
    large := fun i _ q hq hd => by
      rw [(Nat.prime_dvd_prime_iff_eq hq (D.prime _)).mp hd];exact hl _
    pair := fun i hi m hm he =>
      (Nat.coprime_primes (D.prime _) (D.prime _)).mpr
        (fun h => he (G.inject hi hm (injective D h)))
    near := by
      intro i _ m _ j hj q hq hd
      rw [(Nat.prime_dvd_prime_iff_eq hq (D.prime _)).mp hd]
      exact ⟨hn _ _ _ (mem_Icc.mp hj).2,hn _ _ _ (mem_Icc.mp hj).2⟩
    alone := fun i hi m hm j hj he => G.inject hi hm (G.alone j hj ((equal D).mp he))
    cost := fun i _ => by
      simp only [Function.comp_apply,(D.prime _).divisors]
      exact le_trans (card_insert_le ..) (by simp) }
  refine ⟨⟨T,rfl,fun i => D.prime _,fun i => D.lower _,fun i => D.upper _,
    fun i m => close D hc _ _,fun i m => aligned D _ _,fun i => align D _,
    fun i => base D hc _,?_⟩⟩
  intro j hj
  let g (z : ℕ) := (D.Δ.natAbs*(G.cap:ℤ)+j*D.α + D.Δ*(z:ℤ)).toNat
  have hs : T.rows.image (fun i => T.s i j) ⊆ (univ.image (G.z j)).image g := by
    intro n h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ (G.index i)),?_⟩
    unfold g
    rw [← equation,← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
    rfl
  exact (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_image_le)).trans (G.few j hj)

end Line

theorem roster (K H : ℕ) (hr : Mesh.Removal) :
    ∀ᶠ y : ℝ in atTop, ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ exp (y/(2*Mesh.speed (number K))) →
      Nonempty (Roster (number K) K H Q y) := by
  let G := grid K H
  filter_upwards [G.pat.primes hr,eventually_ge_atTop (1:ℝ),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (G.cap:ℝ)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (H:ℝ))]
      with y hy hy' hg hh Q hq hq'
  obtain ⟨D⟩ := hy Q hq hq'
  exact Line.tabulate D hy' hg hh

end LambertVariation.Mirror
