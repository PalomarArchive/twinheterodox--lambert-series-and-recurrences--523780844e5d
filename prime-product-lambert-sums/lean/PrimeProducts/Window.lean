module

public import PrimeProducts.Separation

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open PrimePowersLambert

structure Window (S : Finset Node) (c : Node) (K J Y T L : ℕ) (m : Node → ℕ) : Prop where
  size : ∀ t ∈ S, m t ≤ Y^2
  early : ∀ k, 0 < k → k ≤ K → ∀ i ∈ S, ∀ j ∈ S, projection k i = projection k j →
    (m i+k).primeFactors.card = (m j+k).primeFactors.card
  low : T ≤ (m c + (K+1)).primeFactors.card
  high : (m c + (K+1)).primeFactors.card ≤ T+L
  other : ∀ i ∈ S, ∀ k, K < k → k ≤ J → ¬(i = c ∧ k = K+1) →
    (m i + k).primeFactors.card ≤ L

variable {S : Finset Node} {K J D a M n : ℕ} {m : Node → ℕ}

theorem Fit.window (h : Fit S K J D a M n m) {c : Node} (hc : c ∈ S)
    {R T L Y : ℕ} (hr : R ∣ n + shift D a c (K+1)) (hb : R.Coprime (modulus S D a))
    (hs : ∀ p : ℕ, p.Prime → p ∣ R → ∀ i ∈ S, ∀ l, K < l → l ≤ J → shift D a i l < p)
    (hR : R ≠ 0) (ht : R.primeFactors.card = T)
    (hy : n ≤ Y^2) (hl : ∀ i ∈ S, ∀ k, K < k → k ≤ J →
      (outside (modulus S D a * R) (n + shift D a i k)).card ≤ L) :
    Window S c K J Y T L m := by
  have he (i) (hi : i ∈ S) (k) (hk : K < k) (hj : k ≤ J) :
      ∃ y ≤ L, (m i+k).primeFactors.card = y + if i=c ∧ k=K+1 then T else 0 := by
    let W := modulus S D a * R
    refine ⟨(outside W (m i+k)).card,?_,?_⟩
    · have hv := hl i hi k hk hj
      rw [← h.affine hi hk] at hv
      exact le_trans (card_le_card (filter_subset_filter _ (Nat.primeFactors_mono
        (dvd_mul_left ..) (mul_ne_zero (h.frame.den_pos i).ne' (by omega))))) hv
    rw [prime_split W _ (mul_ne_zero h.frame.modulus_pos.ne' hR),h.marked hc hi hk hj hr hb hs hR]
    split <;> simp [ht]
  obtain ⟨y,hy',he'⟩ := he c hc (K+1) (by omega) h.frame.range
  simp only [and_self,ite_true] at he'
  refine ⟨?_,fun _ hk hk' _ hi _ hj => h.early hk hk' hi hj,by omega,by omega,?_⟩
  · intro i hi
    have hh := Nat.le_mul_of_pos_left (m i) (h.frame.den_pos i)
    have := h.start i hi
    omega
  intro i hi k hk hj hn
  obtain ⟨z,hz,he''⟩ := he i hi k hk hj
  simpa [he'',hn] using hz

def samplingBound (P s T : ℕ) := (P^2)^s * (P*2^T)^T

theorem sample_window (h : Frame S K J D a) {c : Node} (hc : c ∈ S)
    (he : ∀ i ∈ S, M ≤ (den D a i).primeFactors.card ∧
       K*((den D a i).primeFactors.card-M) ≤ M)
    (P T L Y r : ℕ) (hp : 0 < P)
    (hp' : ∀ i ∈ S, den D a i ≤ P ∧ off D i ≤ P ∧
      ∀ k, K < k → k ≤ J → shift D a i k ≤ P)
    (hY : Y = 2^r) (hsize : 2*P + 2*samplingBound P S.card T ≤ Y)
    (hl : S.card * (J+1) * (2*(r+2)) ≤ 2^L) :
    ∃ m, Window S c K J Y T L m := by
  obtain ⟨x,hx⟩ := h.align he
  obtain ⟨R,hR,hb,ht,hs⟩ := fresh_primes P T hp
  have hcop : R.Coprime (modulus S D a) := by
    apply Nat.coprime_of_dvd'
    intro p pp hpr hd
    obtain ⟨i,hi,hi'⟩ := prime_in_prod (R := fun t => den D a t ^ 2) pp hd
    exact ((hs p pp hpr).1.not_ge
      ((Nat.le_of_dvd (h.den_pos i) (pp.dvd_of_dvd_pow hi')).trans (hp' i hi).1)).elim
  let W := modulus S D a * R
  have hw : 0 < W := Nat.mul_pos h.modulus_pos hR
  have hW : W ≤ samplingBound P S.card T := by
    refine Nat.mul_le_mul ?_ hb
    rw [← prod_const]
    exact prod_le_prod fun i hi => Nat.pow_le_pow_left (hp' i hi).1 _
  let v := shift D a c (K+1)
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hcop.symm x (R - v%R)
  let y := z%W+(W-P%W+P)
  have h₁ : P ≤ y := by unfold y;omega
  have h₂ : y ≤ P+2*W := by have := Nat.mod_lt z hw;unfold y;omega
  have h₃ : y ≡ z [MOD W] := by
    simpa only [add_zero] using (Nat.mod_modEq z W).add
      (Nat.modEq_zero_iff_dvd.mpr (mod_neg P W hw))
  let U := S ×ˢ Ioc K J
  let b := fun e : Node × ℕ => y + shift D a e.1 e.2
  have hu : ∀ e ∈ U, 0 < b e ∧ b e ≤ Y := by
    rintro ⟨i,k⟩ hu'
    obtain ⟨hi,hk⟩ := mem_product.mp hu'
    have hh := (hp' i hi).2.2 k (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).2
    change 0 < y + shift D a i k ∧ y + shift D a i k ≤ Y
    omega
  have hcard : U.card ≤ S.card * (J+1) := by
    unfold U
    rw [card_product,Nat.card_Ioc]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨j,hj,hj'⟩ := choose_shift U r Y W L b hY hu (by omega)
    ((Nat.mul_le_mul_right _ hcard).trans hl)
  let n := y+W*j
  have hn : n ≡ z [MOD W] := (mod_step ..).trans h₃
  obtain ⟨m,hm⟩ := hx n ((hn.of_dvd (dvd_mul_right ..)).trans hz)
    (fun i hi => (hp' i hi).2.1.trans (h₁.trans (Nat.le_add_right ..)))
  have hv := (hn.of_dvd (dvd_mul_left ..)).trans hz'
  have hd : R ∣ n+v := ((hv.add_right v).dvd_iff (dvd_refl _)).mpr (mod_neg _ _ hR)
  refine ⟨m,hm.window hc hd hcop (fun p pp hpr i hi l hk hj' =>
    ((hp' i hi).2.2 l hk hj').trans_lt (hs p pp hpr).1) hR.ne' ht ?_ ?_⟩
  · unfold n
    rw [sq]
    have := Nat.mul_le_mul (show W ≤ Y by omega) (show j+1 ≤ Y from hj)
    nlinarith
  intro i hi k hk hk'
  have hv' := hj' (i,k) (mem_product.mpr ⟨hi,mem_Ioc.mpr ⟨hk,hk'⟩⟩)
  change (outside W (y + shift D a i k + W*j)).card ≤ L at hv'
  rwa [add_right_comm] at hv'

end PrimeProducts
