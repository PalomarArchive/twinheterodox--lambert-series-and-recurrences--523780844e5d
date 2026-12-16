module

public import SignedPairs.Grid

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords
variable {s K D L H : ℕ}

structure Grid (s K D L H : ℕ) extends First s K D L H where
  B : ℕ
  b : ℕ
  big : A.D + A.topShift + A.modulus 0 < B
  fit : ∀ h ≤ A.topShift, ∀ i, window.proj h i < B
  pos : 0 < b
  one : b ≡ 1 [MOD B.factorial]
  apart : ∀ i j, i ≠ j → (den B b window.u i).Coprime (den B b window.u j)
  high : ∀ i, ∀ p ∈ (den B b window.u i).primeFactors, B < p
  size : #(univ.biUnion fun i => (den B b window.u i).primeFactors) ≤ D*(20000*D)

theorem arrange (g L H F : ℕ) (hh : 4*g < H) :
    ∃ U : Grid (12^g) (4*g) (lengthD g L) L H, F ≤ U.A.D := by
  obtain ⟨U,hU⟩ := first g L H F hh
  let w := U.window
  let T := U.A.topShift
  let D := lengthD g L
  let _ : Nonempty (Fin D) := ⟨⟨0,length_pos g L⟩⟩
  let B := U.A.D + T + U.A.modulus 0 + univ.sup w.u + univ.sup (w.proj T) + 2*D+1
  have cap (i) : 0 + w.u i < B := by
    have := le_sup (f:=w.u) (mem_univ i)
    unfold B;omega
  have fit (h) (hh : h ≤ T) (i) : w.proj h i < B := by
    have hm : w.proj h i ≤ w.proj T i :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _
    have := le_sup (f:=w.proj T) (mem_univ i)
    unfold B;omega
  obtain ⟨b,hb,ho,ha,hl,hc⟩ := stocks w.split 0 cap
    (by rw [Fintype.card_fin];unfold B D;omega)
  rw [Fintype.card_fin] at hc
  exact ⟨⟨U,B,b,by unfold B T;omega,fit,by omega,ho,ha,hl,hc⟩,hU⟩

namespace Grid

variable (G : Grid s K D L H)

def q := den G.B G.b G.window.u
def off (i : Fin D) := G.B.factorial * G.window.v i
def shift (h : ℕ) (i : Fin D) := G.off i + G.q i*h
def rho (k : ℕ) (i : Fin D) (j : Fin s) := G.shift (G.A.shift k j) i

def outer := univ.biUnion (fun i => (G.q i).primeFactors)
def base := (∏ i, G.q i)^2
def stock := G.A.stock ∪ G.outer

theorem positive (i) : 0 < G.q i := Nat.add_pos_left G.pos _
theorem base_pos : 0 < G.base := pow_pos (prod_pos fun _ _ => G.positive _) _
theorem base_iff {p : ℕ} (hp : p.Prime) : p ∣ G.base ↔ p ∈ G.outer := by
  constructor
  · intro hh
    obtain ⟨i,_,hd⟩ := from_prod hp (hp.dvd_of_dvd_pow hh)
    exact mem_biUnion.mpr ⟨i,mem_univ _,Nat.mem_primeFactors.mpr ⟨hp,hd,(G.positive i).ne'⟩⟩
  intro h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact (Nat.mem_primeFactors.mp hi).2.1.trans ((dvd_prod_of_mem G.q (mem_univ i)).trans
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)))

theorem wide {p : ℕ} (hp : p ∈ G.outer) : G.B < p := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact G.high i p hi

theorem low {p : ℕ} (hp : p ∈ G.stock) : G.A.D < p := by
  rcases mem_union.mp hp with hi|hi
  · exact (G.A.mem_stock hi).2
  have := G.big
  have := G.wide hi
  omega

theorem limit : #G.stock ≤ s*(20000*s)+D*(20000*D) :=
  (card_union_le ..).trans (Nat.add_le_add G.cap G.size)

theorem eq_shift (h i) :
    G.shift h i = G.b*h + G.B.factorial * G.window.proj h i := by
  unfold shift off q den Panel.proj;ring

theorem rho_pos (k) (hk : 0 < k) i j : 0 < G.rho k i j :=
  Nat.add_pos_right _ (Nat.mul_pos (G.positive i) (G.A.shift_pos k hk j))

theorem above {k : ℕ} (hk : K < k) (j) :
    (K+1)*G.A.a ≤ G.A.shift k j := by
  rw [G.A.shift_eq]
  exact (Nat.mul_le_mul_right _ hk).trans (Nat.le_add_right ..)

end Grid

end SignedPairs
