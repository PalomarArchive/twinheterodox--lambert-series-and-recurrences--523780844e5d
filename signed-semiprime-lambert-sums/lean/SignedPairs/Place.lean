module

public import SignedPairs.Split
public import PrimeWords.Guards

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords PrimeWords.Screen
namespace Grid

variable {s K D L H : ℕ} (G : Grid s K D L H)

def peak := (univ.sup G.off) + (univ.sup G.q)*G.A.topShift

def scale (X : ℕ) := X + G.root + G.peak

def focus (i) := G.rho (K+1) i G.A.r.c

def smallClass (c X n : ℕ) := n+(K+1) ≡ c [MOD X.factorial]

structure Place (X : ℕ) (M : Fin D → ℕ) : Prop where
  far : ∀ i, Beyond (G.scale X) (M i)
  apart : ∀ i j, i ≠ j → (M i).Coprime (M j)
  gap : X ≤ G.A.D

def modulus (X : ℕ) (M : Fin D → ℕ) :=
  G.root * X.factorial * ∏ i, (M i)^2

theorem small_stock {X p : ℕ} (hx : X ≤ G.A.D) (hp : p.Prime) (hd : p ∣ G.root) : X < p :=
  hx.trans_lt (G.low ((G.root_iff hp).mp hd))

theorem bound {k : ℕ} (ht : k ≤ H) (i j) : G.rho k i j ≤ G.peak :=
  Nat.add_le_add (le_sup (f:=G.off) (mem_univ i))
    (Nat.mul_le_mul (le_sup (f:=G.q) (mem_univ i)) (G.A.shift_bound ht j))

variable {G} {X c : ℕ} {M : Fin D → ℕ}

theorem Place.pos (h : G.Place X M) : 0 < G.modulus X M :=
  Nat.mul_pos (Nat.mul_pos G.root_pos (Nat.factorial_pos X))
    (prod_pos fun i _ => pow_pos (h.far i).1 _)

theorem Place.beyond (h : G.Place X M) (i : Fin D) {p : ℕ} (hp : p.Prime) (hd : p ∣ M i) :
    X < p ∧ G.root < p ∧ G.peak < p := by
  have hh := (h.far i).2 p (Nat.mem_primeFactors.mpr ⟨hp,hd,(h.far i).1.ne'⟩)
  unfold scale at hh
  omega

theorem Place.crt (h : G.Place X M) (c : ℕ) :
    ∃ a, ∀ n, n ≡ a [MOD G.modulus X M] →
      smallClass (K:=K) c X n ∧ (∀ i, n+G.focus i ≡ M i [MOD (M i)^2]) ∧
        ∃ x m, G.Rows n x m := by
  obtain ⟨r,hr⟩ := G.progress
  have hs : G.root.Coprime X.factorial := by
    apply Nat.coprime_of_dvd'
    intro p hp hd hy
    exfalso
    exact (G.small_stock h.gap hp hd).not_ge (hp.dvd_factorial.mp hy)
  obtain ⟨y,hyr,hyx⟩ := Nat.chineseRemainder hs r (neg X.factorial (K+1)+c)
  have hx : (G.root * X.factorial).Coprime (∏ i, (M i)^2) := by
    apply Nat.Coprime.prod_right
    intro i _
    apply Nat.Coprime.pow_right
    apply Nat.coprime_of_dvd'
    intro p hp hd hy
    obtain ⟨h₁,h₂,_⟩ := h.beyond i hp hy
    exfalso
    rcases hp.dvd_mul.mp hd with hv|hv
    · exact h₂.not_ge (Nat.le_of_dvd G.root_pos hv)
    exact h₁.not_ge (hp.dvd_factorial.mp hv)
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset
    (fun i => neg ((M i)^2) (G.focus i)+M i) (fun i => (M i)^2) univ
    (fun i _ => (pow_pos (h.far i).1 _).ne')
    (fun i _ j _ hne => ((h.apart i j hne).pow_left 2).pow_right 2)
  obtain ⟨a,h₁,h₂⟩ := Nat.chineseRemainder hx y z
  have strip {A n b j : ℕ} (ha : 0 < A) (hn : n ≡ neg A j + b [MOD A]) :
      n + j ≡ b [MOD A] := by
    apply (hn.add_right _).trans
    rw [add_right_comm]
    have dv := (neg_eq (x:=j) ha).mp (Nat.mod_eq_of_lt (neg_lt _ _ ha))
    simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right b
  refine ⟨a,fun n hn => ?_⟩
  have he := (hn.of_dvd (dvd_mul_right ..)).trans h₁
  refine ⟨strip (Nat.factorial_pos _) ((he.of_dvd (dvd_mul_left ..)).trans hyx),fun i => ?_,
    hr n ((he.of_dvd (dvd_mul_right ..)).trans hyr)⟩
  exact strip (pow_pos (h.far i).1 2)
    ((((hn.of_dvd (dvd_mul_left ..)).trans h₂).of_dvd
      (dvd_prod_of_mem (fun j => (M j)^2) (mem_univ i))).trans (hz i (mem_univ i)))

end Grid

end SignedPairs
