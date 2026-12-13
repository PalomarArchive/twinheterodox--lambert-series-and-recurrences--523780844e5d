module

public import PrimeClasses.Window

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open PrimeProducts (Node den off shift modulus mod_neg mod_step rough prime_in_prod)
variable {ι : Type} [Fintype ι] {C : ι → Set ℕ} {U : Finset ι} {A : Finset ℕ}
variable {S : Finset Node} {K J D a B R Y L T H : ℕ} {c : Node}
variable {w u M : ι → ℕ}

theorem sample (sep : separated C) (h : Marks S K J D a B R) (hc : c ∈ S)
    (he : ∀ i ∈ S, ∀ l, M l ≤ counts C (den D a i) l ∧ K*(counts C (den D a i) l-M l) ≤ M l)
    (hR : 0 < R) (hH : 0 < H) (hd : H ≤ D) (hs : H+J ≤ 2^L) (hl : 2*L ≤ J) (ht : 2*L ≤ T)
    (hU : ∀ i, 0 < w i ↔ i ∈ U) (hrc : counts C R = target w T) (hh : counts C H = u)
    (ha : Covers C U D Y A) (ha' : 4*(S.card*(J+1)*A.card) ≤ D) (hA : ∀ p ∈ A, D < p)
    (P r : ℕ) (hp : 0 < P)
    (hp' : ∀ i ∈ S, den D a i ≤ P ∧ off D i ≤ P ∧ ∀ k, K < k → k ≤ J → shift D a i k ≤ P)
    (hY : Y = 2^r) (hD : D ≤ Y) (hsize : 2*P + 2*(modulus S D a*R*D.factorial) ≤ Y)
    (hl' : 2*(S.card * (J+1) * (2*(r+2))) ≤ 2^L) :
    ∃ m, Window C S c K J Y m ∧ Tuned w u (counts C (m c+(K+1))) T := by
  obtain ⟨x,hx⟩ := align sep h.frame he
  let V := modulus S D a * R
  let W := V * D.factorial
  have hw : 0 < W := Nat.mul_pos (Nat.mul_pos h.frame.modulus_pos hR) (Nat.factorial_pos _)
  change 2*P + 2*W ≤ Y at hsize
  have hv : rough D (modulus S D a) := by
    intro p pp hd'
    obtain ⟨i,_,hi⟩ := prime_in_prod (R:=fun t => den D a t ^2) pp hd'
    exact h.frame.den_rough i p pp (pp.dvd_of_dvd_pow hi)
  have hv' : V.Coprime D.factorial := Nat.Coprime.mul_left (coprime_small hv) (coprime_small h.large)
  let v := shift D a c (K+1)
  obtain ⟨z₀,hz₀,hz₀'⟩ := Nat.chineseRemainder h.coprime.symm x (R - v%R)
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hv' z₀ (H+(D.factorial-(K+1)%D.factorial))
  let y := z%W+(W-P%W+P)
  have h₁ : P ≤ y := by unfold y;omega
  have h₂ : y ≤ P+2*W := by have := Nat.mod_lt z hw;unfold y;omega
  have h₃ : y ≡ z [MOD W] := by
    simpa only [add_zero] using (Nat.mod_modEq z W).add
      (Nat.modEq_zero_iff_dvd.mpr (mod_neg P W hw))
  let F := S ×ˢ Ioc K J
  let b := fun e : Node × ℕ => y + shift D a e.1 e.2
  have hu : ∀ e ∈ F, 0 < b e ∧ b e ≤ Y := by
    rintro ⟨i,k⟩ hu'
    obtain ⟨hi,hk⟩ := mem_product.mp hu'
    have hh' := (hp' i hi).2.2 k (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).2
    change 0 < y + shift D a i k ∧ y + shift D a i k ≤ Y
    omega
  have hcard : F.card ≤ S.card * (J+1) := by
    unfold F
    rw [card_product,Nat.card_Ioc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hb := (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right A.card hcard)).trans ha'
  obtain ⟨j,hj,hj'⟩ := avoid_shift F r Y W L b A hY hu (by omega)
    ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hcard)).trans hl') (hb.trans hD)
    (fun p hx => hb.trans (hA p hx).le)
  let n := y+W*j
  have hn : n ≡ z [MOD W] := (mod_step ..).trans h₃
  have hn' := (hn.of_dvd (dvd_mul_right V _)).trans hz
  obtain ⟨m,hm⟩ := hx n ((hn'.of_dvd (dvd_mul_right ..)).trans hz₀)
    (fun i hi => (hp' i hi).2.1.trans (h₁.trans (Nat.le_add_right ..)))
  have hr := (hn'.of_dvd (dvd_mul_left ..)).trans hz₀'
  have hd' : R ∣ n+v := ((hr.add_right v).dvd_iff (dvd_refl _)).mpr (mod_neg _ _ hR)
  have heq : n+(K+1) ≡ H [MOD D.factorial] := by
    apply (((hn.of_dvd (dvd_mul_left ..)).trans hz').add_right _).trans
    rw [add_assoc]
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr
      (mod_neg (K+1) D.factorial (Nat.factorial_pos _))).add_left H
  have upper (v : ℕ) (hh' : v ≤ Y) : v+W*j ≤ Y^2 := by
    rw [sq]
    nlinarith [Nat.mul_le_mul (show W ≤ Y by omega) (show j+1 ≤ Y from hj)]
  refine ⟨m,hm.window h hc heq hd' hR.ne' hH hd hs hl ht hU hrc hh ha (upper y (by omega)) ?_⟩
  intro i hi k hk hk'
  have he' : (i,k) ∈ F := mem_product.mpr ⟨hi,mem_Ioc.mpr ⟨hk,hk'⟩⟩
  have eq : n+shift D a i k = b (i,k)+W*j := add_right_comm ..
  rw [eq]
  exact ⟨upper _ (hu _ he').2,hj' _ he'⟩

end PrimeClasses
