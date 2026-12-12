module

public import PrimeProducts.Geometry

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open PrimePowersLambert

def modulus (S : Finset Node) (D a : ℕ) := ∏ t ∈ S, (den D a t)^2

structure Fit (S : Finset Node) (K J D a M n : ℕ) (m : Node → ℕ) : Prop where
  frame : Frame S K J D a
  start : ∀ i ∈ S, off D i + den D a i*m i = n
  loss : ∀ i ∈ S, ∀ k, 0 < k → k ≤ K →
    (den D a i*(m i+k)).primeFactors.card = (m i+k).primeFactors.card + M
  clean : ∀ i ∈ S, ∀ k, K < k → k ≤ J →
    ∀ p : ℕ, p.Prime → p ∣ den D a i → ¬p ∣ m i+k

variable {S : Finset Node} {K J D a M n : ℕ} {m : Node → ℕ}

theorem Frame.modulus_pos (h : Frame S K J D a) : 0 < modulus S D a :=
  prod_pos fun i _ => pow_pos (h.den_pos i) _

theorem Frame.align (h : Frame S K J D a)
    (he : ∀ i ∈ S, M ≤ (den D a i).primeFactors.card ∧
       K*((den D a i).primeFactors.card-M) ≤ M) :
    ∃ x : ℕ, ∀ n : ℕ, n ≡ x [MOD modulus S D a] → (∀ i ∈ S, off D i ≤ n) →
      ∃ m : Node → ℕ, Fit S K J D a M n m := by
  have hh := fun (i : Node) (hi : i ∈ S) => choose_loss (den D a i) K J M
    (h.den_pos i).ne' (fun p hp hd => h.size.trans (h.den_rough i p hp hd))
    h.range.le (he i hi).1 (he i hi).2
  choose! t ht using hh
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset
    (fun i => off D i + den D a i * t i) (fun i => (den D a i)^2) S
    (fun i _ => (pow_pos (h.den_pos i) _).ne')
    (fun i hi j hj hij => Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (h.coprime hi hj hij)))
  refine ⟨x,?_⟩
  intro v hv ho
  let f := fun i => (v - off D i) / den D a i
  have hs (i) (hi : i ∈ S) :
      off D i + den D a i * f i = v ∧ f i ≡ t i [MOD den D a i] := by
    have hc := (hv.of_dvd (dvd_prod_of_mem (fun j => (den D a j)^2) hi)).trans (hx i hi)
    have hd : den D a i ∣ v - off D i := by
      rw [← Nat.modEq_iff_dvd' (ho i hi)]
      exact (mod_step _ _ _).symm.trans (hc.symm.of_dvd (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)))
    have hv' : off D i + den D a i * f i = v := by
      unfold f
      rw [Nat.mul_div_cancel' hd,Nat.add_sub_of_le (ho i hi)]
    refine ⟨hv',?_⟩
    rw [← hv',sq] at hc
    exact Nat.ModEq.mul_left_cancel' (h.den_pos i).ne' (hc.add_left_cancel' _)
  refine ⟨f,h,fun i hi => (hs i hi).1,?_,?_⟩
  · intro i hi k hk hk'
    exact (ht i hi _ (hs i hi).2 k hk (hk'.trans h.range.le)).1 hk'
  intro i hi k hk hj
  exact (ht i hi _ (hs i hi).2 k (by omega) hj).2 hk

theorem Fit.early (h : Fit S K J D a M n m) {k : ℕ} (hk : 0 < k) (hk' : k ≤ K)
    {i j : Node} (hi : i ∈ S) (hj : j ∈ S) (he : projection k i = projection k j) :
    (m i+k).primeFactors.card = (m j+k).primeFactors.card := by
  have eq (t : Node) (ht : t ∈ S) : ((den D a t * (m t+k):ℕ):ℤ) =
      n + (k:ℤ)*a + D.factorial * projection k t := by
    rw [← h.start t ht,den,off,projection,ite_eq_right hk.ne']
    push_cast;ring
  have hv : den D a i * (m i+k) = den D a j * (m j+k) := by
    apply Int.ofNat_inj.mp
    rw [eq i hi,eq j hj,he]
  apply Nat.add_right_cancel (m := M)
  rw [← h.loss i hi k hk hk',← h.loss j hj k hk hk',hv]

end PrimeProducts
