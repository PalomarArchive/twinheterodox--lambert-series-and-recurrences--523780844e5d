module

public import FormPrimes.Power.Supply

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular
open Sieve Filter

structure Data (a : ℕ → ℤ) (b r : ℕ) where
  A : ℕ
  N : ℕ
  m : ℕ
  R : ℝ
  C : ℝ
  C' : ℝ
  base : 2 ≤ b
  period : 0 < r
  power : 0 < A
  center : 0 < m
  bound : ∀ d, |a d| ≤ N
  size : (N:ℤ) < (b:ℤ)^m
  integral : AllWhole b (contribution a)
  abundance : ∀ᶠ Z : ℝ in Filter.atTop, Z < ((hits (light a R) (Z^A)).card:ℝ)
  weight : ∀ e : ℕ, 0 < e → Sieve.weight (4*((r*b^m:ℕ):ℝ)) e ≤ C*(e:ℝ)^(1/4:ℝ)
  lift : Law.LiftBound (r*b^m) C'

open Real Filter
variable {s : Settings} {a : ℕ → ℤ} {N b r : ℕ} {C ρ η B u Y : ℝ}

theorem Data.exists_of_whole (hb : 2 ≤ b) (hr : 0 < r) (ha : Bounded a)
    (hu : Unbounded (support a)) (hw : AllWhole b (contribution a)) :
    Nonempty (Data a b r) := by
  obtain ⟨A,R,hA,hR⟩ := support_bound hb ha hu hw
  obtain ⟨N,hN⟩ := ha
  let m := N+1
  have hm : N < b^m := (Nat.lt_succ_self N).trans (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left hb _))
  have hd : 0 < r*b^m := Nat.mul_pos hr (pow_pos (by omega) _)
  obtain ⟨C,_,hc⟩ := power_cost _ hd
  obtain ⟨C',hc'⟩ := Law.exists_lift hd
  exact ⟨⟨A,N,m,R,C,C',hb,hr,hA,Nat.succ_pos _,hN,by exact_mod_cast hm,hw,hR,hc,hc'⟩⟩

namespace Settings
variable {d : Data a b r}

structure Applicable (s : Settings) (d : Data a b r) (C ρ η B : ℝ) : Prop where
  n : s.n = r*b
  m : s.m = d.m
  degree : s.D = r*b^d.m
  support : s.A = d.A
  space : s.Space
  loss : s.Loss d.C
  distribution : s.Distribution C ρ η
  reserve : s.Reserve C ρ B
  matching : s.Matchable
  divisor : d.R ≤ room s.J
  lifting : d.C' ≤ room s.J
  decay : d.N*(4/5:ℝ)^s.J*(1-4/5)⁻¹ < 1/2
  limit : (s.errors:ℝ) ≤ s.Z
  search : (2*s.Z)^r*s.L ≤ s.Z^s.K

theorem Applicable.shortage (w : s.Applicable d C ρ η B)
    (H : LargeSieve C) (hc : 1 ≤ C)
    (h : s.Z < ((hits (light a d.R) (s.Z^d.A)).card:ℝ))
    (p : Patch a r s.L s.Z s.errors) :
    (p.P.card:ℝ) < 2*s.floor + ((s.errors:ℝ)+1)*s.K := by
  have hm := w.space
  rw [← w.support] at h
  have hs : s.errors < (hits (light a d.R) (s.Z^s.A)).card := by
    exact_mod_cast w.limit.trans_lt h
  obtain ⟨t,ht,hl,hd,hn,hg⟩ := p.start hs hm.starts
  have ht' : t ≤ s.L := by exact_mod_cast hl.trans hm.starts
  have hp : p.usable t ⊆ p.P := sdiff_subset
  have hw := hp.trans p.primes
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (p.size_usable hm.hz hm.patch ht ht')
  push_cast at hu
  by_contra! he
  obtain ⟨S,g⟩ := supply H hc hm w.distribution w.reserve hw (by linarith)
  have i : s.Input p.E (p.usable t) t d.C d.C' :=
    ⟨ht,hl,hd.trans w.divisor,p.size,fun _ h => (p.range _ h).1,hw,
      fun _ h => (p.eligible h).2,by rw [w.degree];exact d.lift,w.lifting,
      by rw [w.degree];exact d.weight⟩
  apply g.conflict p hm w.loss i w.matching w.n (by rw [w.m,w.degree]) d.bound d.base
    d.integral w.decay (Subset.refl _) hg hn
  rw [w.m]
  exact (p.norm _ d.bound _).trans_lt d.size

theorem Applicable.count (w : s.Applicable d C ρ η B)
    (H : LargeSieve C) (hc : 1 ≤ C)
    (h : s.Z < ((hits (light a d.R) (s.Z^d.A)).card:ℝ))
    (he : ⌊u⌋₊ = s.errors) (hy : s.Z^s.K ≤ Y) :
    ((few a r s.Z Y u).card:ℝ) < 2*s.floor + ((s.errors:ℝ)+1)*s.K + s.errors*s.K := by
  have hs : few a r s.Z Y u ⊆ few a r s.Z (s.Z^s.K) u := by
    intro p hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp,le_trans (Nat.cast_le.mpr (card_le_card ?_)) ht⟩
    exact filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hy))
  apply lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hs))
  rcases (few a r s.Z (s.Z^s.K) u).eq_empty_or_nonempty with hh|hh
  · rw [hh,card_empty,Nat.cast_zero]
    have := w.loss.base
    positivity
  have hpatch := correct d.period w.space.hz w.search le_rfl hh
  rw [he] at hpatch
  obtain ⟨p,hp⟩ := hpatch
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hp
  push_cast at hu
  exact hu.trans_lt (add_lt_add_left (w.shortage H hc h p) _)

end Settings
end Modular

end PowerClasses
