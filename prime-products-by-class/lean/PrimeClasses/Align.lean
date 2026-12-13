module

public import PrimeClasses.Loss

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset

open PrimePowersLambert

open PrimeProducts (Node Frame den off shift modulus mod_step prime_in_prod)
variable {ι : Type}

structure Fit (C : ι → Set ℕ) (S : Finset Node) (K J D a n : ℕ) (M : ι → ℕ) (m : Node → ℕ) : Prop where
  frame : Frame S K J D a
  start : ∀ i ∈ S, off D i + den D a i*m i = n
  loss : ∀ i ∈ S, ∀ k, 0 < k → k ≤ K →
    counts C (den D a i*(m i+k)) = counts C (m i+k) + M
  clean : ∀ i ∈ S, ∀ k, K < k → k ≤ J →
    ∀ p : ℕ, p.Prime → p ∣ den D a i → ¬p ∣ m i+k

variable {S : Finset Node} {K J D a n : ℕ} {M : ι → ℕ} {C : ι → Set ℕ} {m : Node → ℕ}

theorem align (sep : separated C) (h : Frame S K J D a)
    (he : ∀ i ∈ S, ∀ l, M l ≤ counts C (den D a i) l ∧
       K*(counts C (den D a i) l-M l) ≤ M l) :
    ∃ x : ℕ, ∀ n : ℕ, n ≡ x [MOD modulus S D a] → (∀ i ∈ S, off D i ≤ n) →
      ∃ m : Node → ℕ, Fit C S K J D a n M m := by
  have hh := fun (i : Node) (hi : i ∈ S) => choose_loss sep (den D a i) K J M
    (h.den_pos i).ne' (fun p hp hd => h.size.trans (h.den_rough i p hp hd))
    h.range.le (he i hi)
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

theorem Fit.early (h : Fit C S K J D a n M m) {k : ℕ} (hk : 0 < k) (hk' : k ≤ K)
    {i j : Node} (hi : i ∈ S) (hj : j ∈ S) (he : projection k i = projection k j) :
    counts C (m i+k) = counts C (m j+k) := by
  have eq (t : Node) (ht : t ∈ S) : ((den D a t * (m t+k):ℕ):ℤ) =
      n + (k:ℤ)*a + D.factorial * projection k t := by
    rw [← h.start t ht,den,off,projection,ite_eq_right hk.ne']
    push_cast;ring
  have hv : den D a i * (m i+k) = den D a j * (m j+k) := by
    apply Int.ofNat_inj.mp
    rw [eq i hi,eq j hj,he]
  suffices counts C (m i+k) + M = counts C (m j+k) + M from add_right_cancel this
  rw [← h.loss i hi k hk hk',← h.loss j hj k hk hk',hv]

theorem Fit.affine (h : Fit C S K J D a n M m) {t : Node} (ht : t ∈ S)
    {k : ℕ} (hk : K < k) : den D a t * (m t+k) = n + shift D a t k := by
  rw [← h.start t ht,mul_add,mul_comm _ k,← h.frame.shift_eq ht hk];ring

theorem Fit.avoid (h : Fit C S K J D a n M m) {t : Node} (ht : t ∈ S)
    {k : ℕ} (hk : K < k) (hj : k ≤ J)
    {p : ℕ} (hp : p.Prime) (hw : p ∣ modulus S D a) : ¬ p ∣ m t + k := by
  intro hd
  obtain ⟨i,hi,hi'⟩ := prime_in_prod (R := fun x => den D a x ^ 2) hp hw
  have hu := hp.dvd_of_dvd_pow hi'
  have hl := h.frame.den_rough i p hp hu
  have h₁ : p ∣ n + shift D a t k := by
    rw [← h.affine ht hk]
    exact dvd_mul_of_dvd_right hd _
  have h₂ : p ∣ n + shift D a i k := by
    rw [← h.affine hi hk]
    exact dvd_mul_of_dvd_left hu _
  have hv := (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  have ha := hp.coprime_iff_not_dvd.mpr (mt (Nat.Prime.dvd_factorial hp).mp hl.not_ge)
  have he := Nat.ModEq.cancel_left_of_coprime ha ((hv.add_left_cancel' n).add_left_cancel' (k*a))
  have hh := he.eq_of_lt_of_lt ((h.frame.digit_lt ht hk hj).trans hl)
    ((h.frame.digit_lt hi hk hj).trans hl)
  have hi' : t = i := (h.frame.code k hj (.inr hk)).2 ht hi
    (by rw [h.frame.repr ht hk,h.frame.repr hi hk,hh])
  subst i
  exact h.clean t ht k hk hj p hp hu hd

end PrimeClasses
