module

public import LambertVariation.Factors

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real Sieve Walk
open scoped Classical

variable {a N K H Z i k j t n r b : ℕ} {f : ℕ → ℤ} {X y : ℝ}
  {U : Layout a N K H Z} {V : Assignment U.tab Z t}

def Layout.input (L : Layout a N K H Z) (n i : ℕ) := (n+L.tab.base i)/L.tab.p i

def Layout.offsetAt (L : Layout a N K H Z) (f : ℕ → ℤ) (i j : ℕ) :=
  contribution f (L.known i j/L.tab.p i)

def Layout.residue (L : Layout a N K H Z) (f : ℕ → ℤ) (n i j : ℕ) :=
  contribution f (L.input n i+j)-L.offsetAt f i j

structure Experiment (U : Layout a N K H Z) (f : ℕ → ℤ) (b : ℕ) (X y : ℝ) where
  q : ℕ → ℕ
  h : ℕ → ℕ
  E : ℕ → Finset ℕ
  hb : 2 ≤ b
  prime : ∀ i, (U.tab.p i).Prime
  narrow : ∀ i k, Narrow (U.tab.p i) (U.tab.p k) y
  same : ∀ i k, ∀ j ∈ Icc 1 K, U.tab.p i ≡ U.tab.p k [MOD h j]
  mass : ∀ j ∈ Icc 1 K, ((E j).card:ℝ) ≤ exp (y/4)
  cost : ∀ j ∈ Icc 1 K, ((U.train.m j).divisors.card:ℝ) ≤ exp (y/4)
  test : ∀ j ∈ Icc 1 K, Changes f (q j) (h j) X (E j)
  power : ∀ j ∈ Icc 1 K, U.train.m j = q j^(b^j-1)
  few : ∀ j ∈ Icc 1 K, (K+1)^8*(U.tab.rows.image (fun i => U.tab.s i j)).card ≤ N
  full : U.tab.rows.card = N

namespace Frame
variable (J : Frame U V)

include J in
theorem early (hr : U.Placed V r) (hi : i ∈ U.tab.rows) (hj : j ∈ Icc 1 K) :
    (r+U.tab.s i j).gcd (U.W V) = U.known i j := by
  rw [Layout.early J.fits hr hi hj,U.known_early _ hj]

include J in
theorem surplus (hr : U.Placed V r) (hi : i ∈ U.tab.rows) (hj : j ∈ Icc 1 K)
    (hn : n ∈ (J.draw r).pool) {u : ℕ} (he : U.known i j = U.tab.p i*u) :
    U.residue f n i j = extra f u ((n+U.tab.s i j)/U.known i j) := by
  have hh : (J.Y hi).g r j = U.known i j := J.early hr hi hj
  have hu : U.input n i+j = u * ((n+U.tab.s i j)/U.known i j) := by
    have h := (J.Y hi).quotient hn (J.divides hr hi hn) (hh.trans he)
    rw [Row.rest,hh] at h
    exact h
  rw [Layout.residue,Layout.offsetAt,hu,extra,he,Nat.mul_div_cancel_left _ (U.tab.pos i hi)]

end Frame

namespace Experiment
variable (T : Experiment U f b X y)

def bad (n : ℕ) :=
  ∃ i ∈ U.tab.rows, ∃ k ∈ U.tab.rows, ∃ j ∈ Icc 1 K,
    hits (U.tab.s i j) (U.known i j) (U.tab.p i) (U.tab.p k) (T.E j) n

theorem agree (J : Frame U V) (hr : U.Placed V r) (hn : n ∈ (J.draw r).pool)
    (hgood : ¬T.bad n) (hi : i ∈ U.tab.rows) (hk : k ∈ U.tab.rows) (hj : j ∈ Icc 1 K)
    (hx : (↑(T.q j*(n+U.tab.s i j)):ℝ) ≤ X)
    (he : U.tab.s i j = U.tab.s k j) :
    U.residue f n i j ≡ U.residue f n k j [ZMOD (b:ℤ)^j] := by
  by_cases hne : i=k
  · rw [hne]
  obtain ⟨e,hg,ha,hb,hc⟩ := U.factors hi hk hne hj he
  have hu := J.early hr hi hj
  have hu' := J.early hr hk hj
  have he' : U.known k j = U.known i j := by rw [← hu',← hu,he]
  have hg' := hg.trans (mul_left_comm ..)
  rw [J.surplus hr hi hj hn hg,J.surplus hr hk hj hn (he'.trans hg'),he',← he]
  have hv : (n+U.tab.s i j).gcd (U.W V) = U.known i j :=
    ((J.draw r).gcd_at hn (U.tab.s i j)).trans hu
  have hj' : j ∈ Icc 1 H :=
    mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (Nat.le_of_succ_le U.high)⟩
  have hw := Layout.guarded J.fits hr hi hj'
  rw [hu] at hw
  have hpos : 0 < n+U.tab.s i j := by
    have := Nat.mul_pos (mem_Icc.mp hj).1 (U.tab.pos _ hi)
    unfold Labels.s;omega
  have hv' : U.known i j ∣ n+U.tab.s i j := hv ▸ Nat.gcd_dvd_left ..
  have hp := Nat.div_pos (Nat.le_of_dvd hpos hv') (show 0 < U.known i j by
    rw [← hv];exact Nat.gcd_pos_of_pos_left _ hpos)
  have ht := (hw.clean hv (U.pos V)).symm.of_dvd_left (show U.known i j ∣ U.W V by
    rw [← hv];exact Nat.gcd_dvd_right ..)
  rw [← Nat.cast_pow]
  refine (T.test j hj).ordered (pow_pos (by have := T.hb;omega : 0<b) _)
    (T.power j hj) (T.prime _) (T.prime _) (T.same i k j hj) hg ha hb hc ht rfl hp hx
    (fun h => hgood ⟨i,hi,k,hk,j,hj,h⟩) ?_
  intro h
  apply hgood
  refine ⟨k,hk,i,hi,j,hj,?_⟩
  rwa [he',← he]

end Experiment
end LambertVariation.Congruence
