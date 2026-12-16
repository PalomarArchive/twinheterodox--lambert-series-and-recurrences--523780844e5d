module

public import SignedPairs.Outer

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords PrimeWords.Screen
namespace Grid

variable {s K D L H : ℕ} (G : Grid s K D L H)

def root := G.base * G.A.modulus 0

theorem root_pos : 0 < G.root := Nat.mul_pos G.base_pos (G.A.modulus_pos _)

theorem root_iff {p : ℕ} (hp : p.Prime) : p ∣ G.root ↔ p ∈ G.stock := by
  rw [root,hp.dvd_mul,G.base_iff hp,G.A.modulus_iff 0 hp,stock,mem_union,or_comm]

structure Rows (n : ℕ) (x : Fin D → ℕ) (m : Fin D → Fin s → ℕ) : Prop where
  start : ∀ i, G.A.Starts (x i) (m i)
  eq : ∀ i, n + G.off i = G.q i*x i
  exact : ∀ i, G.q i ∣ x i

theorem q_one (i) : G.q i ≡ 1 [MOD G.B.factorial] :=
  (step_mod _ _ _).trans G.one

theorem progress :
    ∃ r, ∀ n, n ≡ r [MOD G.root] → ∃ x m, G.Rows n x m := by
  obtain ⟨a,ha⟩ := G.A.start_class 0
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset
    (fun i => neg (G.q i^2) (G.off i)) (fun i => G.q i^2) univ
    (fun i _ => (pow_pos (G.positive i) _).ne')
    (fun i _ j _ h => ((G.apart i j h).pow_left 2).pow_right 2)
  have hc : G.base.Coprime (G.A.modulus 0) := by
    apply Nat.coprime_of_dvd'
    intro p hp hy hz
    have := G.wide ((G.base_iff hp).mp hy)
    have := Nat.le_of_dvd (G.A.modulus_pos _) hz
    have := G.big
    omega
  obtain ⟨r,h₁,h₂⟩ := Nat.chineseRemainder hc b a
  refine ⟨r,fun n hn => ?_⟩
  have per (i) : ∃ x, n+G.off i = G.q i*x ∧ G.q i ∣ x ∧ ∃ m, G.A.Starts x m := by
    have hq : G.q i^2 ∣ G.base := pow_dvd_pow_of_dvd (dvd_prod_of_mem G.q (mem_univ i)) 2
    have he := (((hn.of_dvd (dvd_mul_right ..)).trans h₁).of_dvd hq).trans (hb i (mem_univ i))
    have hp := pow_pos (G.positive i) 2
    have hd : G.q i^2 ∣ n+G.off i :=
      (neg_eq hp).mp (he.trans (Nat.mod_eq_of_lt (neg_lt _ _ hp)))
    rw [sq] at hd
    obtain ⟨x,eq⟩ := hd
    rw [mul_assoc] at eq
    refine ⟨G.q i*x,eq,dvd_mul_right ..,ha _ ?_⟩
    have hi : G.A.modulus 0 ∣ G.B.factorial :=
      Nat.dvd_factorial (G.A.modulus_pos _) (by have := G.big;omega)
    have hall : n+G.off i ≡ a [MOD G.A.modulus 0] :=
      ((step_mod _ _ _).of_dvd hi).trans ((hn.of_dvd (dvd_mul_left ..)).trans h₂)
    rw [eq] at hall
    exact (show G.q i*(G.q i*x) ≡ G.q i*x [MOD G.A.modulus 0] by
      simpa only [one_mul] using ((G.q_one i).of_dvd hi).mul_right (G.q i*x)).symm.trans hall
  choose x hx hx' h using per
  choose m hm using h
  exact ⟨x,m,hm,hx,hx'⟩

variable {G} {n : ℕ} {x : Fin D → ℕ} {m : Fin D → Fin s → ℕ} {k : ℕ}

theorem Rows.eval (w : G.Rows n x m) (h i) :
    n + G.shift h i = G.q i*(x i+h) := by
  rw [shift,← add_assoc,w.eq,mul_add]

theorem Rows.eval₂ (w : G.Rows n x m) (k i j) :
    n + G.rho k i j = G.q i*(G.A.q j*(m i j+k)) := by
  rw [rho,w.eval,(w.start i).eval]

theorem Rows.firstFree (w : G.Rows n x m) (hk : 0 < k) (ht : k ≤ H) (i j) :
    (G.A.q j).Coprime (m i j+k) := by
  apply Nat.coprime_of_dvd'
  intro p hp hy hz
  have hh := ((w.start i).keep j p
    (Nat.mem_primeFactors.mpr ⟨hp,hy,(G.A.positive _).ne'⟩) k ht).mp hz
  rw [G.flat] at hh
  omega

theorem Rows.secondFree (w : G.Rows n x m) {h : ℕ} (hp : 0 < h) (ht : h ≤ G.A.topShift) (i) :
    (G.q i).Coprime (x i+h) := by
  apply Nat.coprime_of_dvd'
  intro p pr hy hz
  have hh := G.high i p (Nat.mem_primeFactors.mpr ⟨pr,hy,(G.positive _).ne'⟩)
  have := Nat.le_of_dvd hp ((Nat.dvd_add_right (hy.trans (w.exact i))).mp hz)
  have := G.big
  omega

end Grid

end SignedPairs
