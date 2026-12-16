module

public import SignedPairs.Place

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords PrimeWords.Screen
namespace Grid

variable {s K D L H : ℕ} (G : Grid s K D L H)

structure Budget (c X T J : ℕ) : Prop where
  wide : 2*(D*s)*H ≤ X
  cap : X ≤ G.A.D
  center : 0 < c
  square : c^2 ≤ X
  many : D*s ≤ 2^J
  stock : #G.stock+D*T ≤ H

structure Test (c X J Y : ℕ) (M : Fin D → ℕ) (n : ℕ) (m : Fin D → Fin s → ℕ) : Prop where
  rows : ∃ x, G.Rows n x m
  small : smallClass (K:=K) c X n
  signals : ∀ i, n+G.focus i ≡ M i [MOD (M i)^2]
  cost : ∀ k, 0 < k → ∀ i j,
    #(outside (G.modulus X M) (m i j+k)) ≤ 300*(J+k+1)
  avoid : ∀ k, 0 < k → k ≤ H → ∀ i j, ∀ p ∈ outside (G.modulus X M) (m i j+k), Y < p

variable {G} {X c T J Y : ℕ} {M : Fin D → ℕ}

theorem sample (b : G.Budget c X T J) (h : G.Place X M) (hd : 0 < D) (Y : ℕ) :
    ∃ n m, G.Test c X J Y M n m := by
  obtain ⟨a,ha⟩ := h.crt c
  let P := fun k => univ.image (fun z : Fin D × Fin s => G.rho k z.1 z.2)
  have hs := (G.A.r.c).isLt
  let A := univ.sup G.off + (univ.sup G.q)*G.A.size
  have size (k) (_ : 0 < k) : #(P k) ≤ D*s :=
    card_image_le.trans (by simp)
  have rg (k) (hk : 0 < k) (x) (hx : x ∈ P k) : 0 < x ∧ x ≤ A*(k+1) := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    refine ⟨G.rho_pos _ hk i j,?_⟩
    unfold A
    rw [add_mul,mul_assoc]
    exact Nat.add_le_add ((le_sup (f:=G.off) (mem_univ i)).trans
      (Nat.le_mul_of_pos_right _ (by omega))) (Nat.mul_le_mul
        (le_sup (f:=G.q) (mem_univ i)) (G.A.shift_size k j))
  obtain ⟨n,hn,hv⟩ := joint P (by exact Nat.mul_pos hd (by omega)) b.many h.pos
    a H Y A size rg
  obtain ⟨hx,hm,x,m,w⟩ := ha n hn
  have sub (k) (hk : 0 < k) i j :
      outside (G.modulus X M) (m i j+k) ⊆ outside (G.modulus X M) (n + G.rho k i j) := by
    rw [w.eval₂]
    apply filter_subset_filter
    apply Nat.primeFactors_mono
    · exact (dvd_mul_left ..).trans (dvd_mul_left ..)
    exact (Nat.mul_pos (G.positive _) (Nat.mul_pos (G.A.positive _) (by omega))).ne'
  have inside (k i j) : G.rho k i j ∈ P k :=
    mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  refine ⟨n,m,⟨x,w⟩,hx,hm,fun k hk i j => (card_le_card (sub k hk i j)).trans
    (hv k hk _ (inside k i j)).1,?_⟩
  intro k hk ht i j p hp
  rcases (hv k hk _ (inside k i j)).2 ht p (sub k hk i j hp) with hl|hl
  · obtain ⟨he,hn'⟩ := mem_filter.mp hp
    have hh := (Nat.prime_of_mem_primeFactors he).dvd_factorial.mpr (hl.trans b.wide)
    exact (hn' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _)).elim
  exact hl

end Grid

end SignedPairs
