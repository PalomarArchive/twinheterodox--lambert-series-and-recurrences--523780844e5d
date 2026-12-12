module

public import PrimePowersLambert.Scales

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def slots (g : ℕ) (S : Finset (ℕ × ℕ × ℤ)) := S ×ˢ Ioc (4*g) (16*g)

def shift (A : ℕ) (z : (ℕ × ℕ × ℤ) × ℕ) :=
  z.2 + A * (z.2*z.1.1-z.1.2.1)

def Plan (g D A U x : ℕ) (S : Finset (ℕ × ℕ × ℤ)) : Prop :=
  S.card = 12^g ∧ bounded (4*g) S ∧ (∑ i ∈ S, i.2.2) = 0 ∧
  (∀ k, 0 < k → k ≤ 4*g → balanced k S) ∧
  0 < U ∧ U ≤ 2^(2^(50*g)) ∧ D ∣ A ∧ A ∣ U ∧ x < U ∧ A ∣ x ∧
  (∀ i ∈ S, dilation A i ∣ U ∧ x ≡ A*i.2.1 [MOD dilation A i]) ∧
  ∀ p : ℕ, ¬ p ∣ U → Set.InjOn (fun z => shift A z % p) (slots g S : Set _)

theorem shifted_distinct (g A C : ℕ) (S : Finset (ℕ × ℕ × ℤ)) (ha : 16*g < A)
    (hb : bounded (4*g) S)
    (hu : ∀ k, k ≤ 16*g → (k=0 ∨ 4*g < k) → uniqueDigits (C^(2*g)) k S) :
    Set.InjOn (shift A) (slots g S : Set _) := by
  rintro ⟨i,k⟩ hi ⟨j,l⟩ hj he
  simp only [SetLike.mem_coe,slots,mem_product,mem_Ioc] at hi hj
  simp only [shift] at he
  have hh := congrArg (· % A) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hi.2.2.trans_lt ha),
    Nat.mod_eq_of_lt (hj.2.2.trans_lt ha)] at hh
  subst l
  have ht := Nat.eq_of_mul_eq_mul_left (by omega : 0 < A) (Nat.add_left_cancel he)
  have h₁ : i.2.1 ≤ k*i.1 := (hb i hi.1).1.trans (Nat.mul_le_mul_right _ hi.2.1.le)
  have h₂ : j.2.1 ≤ k*j.1 := (hb j hj.1).1.trans (Nat.mul_le_mul_right _ hi.2.1.le)
  have h₃ := congrArg (fun t : ℕ => (t:ℤ)) ht
  simp only [Int.natCast_sub h₁,Int.natCast_sub h₂,Nat.cast_mul] at h₃
  refine Prod.ext ?_ rfl
  apply (hu k hi.2.2 (.inr hi.2.1)).2 hi.1 hj.1
  simpa only [projection,ite_eq_right (by omega : k ≠ 0)] using h₃

theorem design (g D : ℕ) (hg : 0 < g) (hd : 0 < D) (hD : D ≤ g) :
    ∃ A U x S, Plan g D A U x S := by
  let C := 10*(16*g+1)
  let B := C^(2*g)
  let F := 2^((2^g)^20)
  obtain ⟨S,hs,hb,hz,he,hu⟩ := configuration g (16*g) C hg le_rfl
  let A := D*(16*g+1)*differences S Prod.fst
  have ha : 16*g < A := lt_of_lt_of_le (Nat.lt_succ_self _)
    ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_mul_of_pos_right _ (differences_pos ..)))
  have had : D ∣ A := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hi : Set.InjOn Prod.fst (S : Set (ℕ × ℕ × ℤ)) := by
    intro i h₁ j h₂ hx
    apply (hu 0 (by omega) (.inl rfl)).2 h₁ h₂
    simp [projection,hx]
  have hu' : ∀ i ∈ S, i.1 ≤ B := by
    intro i h
    have hh := (hu 0 (by omega) (.inl rfl)).1 i h
    simp only [projection,ite_true] at hh
    exact_mod_cast hh.2.le
  obtain ⟨hf,hf',hf''⟩ := first_bound g D C B S.card hg hD rfl rfl hs
  have hC : 0 < C := by unfold C;omega
  have hA : A ≤ F := (Nat.mul_le_mul_left _ (differences_le S Prod.fst B (by
    unfold B;positivity) hu')).trans hf
  have hF : 16*g+1 ≤ F := le_trans (by unfold C;omega : 16*g+1 ≤ C) hf''
  have hF' : 2 ≤ F := by omega
  have hqq : ∀ i ∈ S, dilation A i ≤ F^3 := by
    intro i h
    unfold dilation
    have hh : A*i.1 ≤ F*F := Nat.mul_le_mul hA ((hu' i h).trans hf')
    nlinarith [Nat.mul_le_mul_right (F^2) hF']
  have hr : ∀ z ∈ slots g S, shift A z ≤ F^3 := by
    rintro ⟨i,k⟩ h
    simp only [slots,mem_product,mem_Ioc] at h
    have h' := (hu k h.2.2 (.inr h.2.1)).1 i h.1
    simp only [projection,ite_eq_right (by omega : k ≠ 0)] at h'
    have ht : k*i.1-i.2.1 ≤ F := by
      have hh : (k:ℤ)*i.1-i.2.1 < F := h'.2.trans_le (by exact_mod_cast hf')
      have := Int.natCast_mul k i.1
      omega
    simp only [shift]
    have hh := Nat.mul_le_mul hA ht
    nlinarith [Nat.mul_le_mul_right (F^2) hF',h.2.2]
  let U := A*(∏ i ∈ S, dilation A i)*differences (slots g S) (shift A)
  have h₁ : 0 < U := Nat.mul_pos (Nat.mul_pos (by omega)
    (prod_pos fun _ _ => by unfold dilation;omega)) (differences_pos ..)
  have h₂ : A ∣ U := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have h₃ : ∀ i ∈ S, dilation A i ∣ U := fun i h =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_prod_of_mem (dilation A) h) _) _
  obtain ⟨x,hx,hdx,h₄⟩ := simultaneous A U S (dvd_mul_left ..) hi h₁ h₂ h₃
  refine ⟨A,U,x,S,hs,hb,hz,he,h₁,?_,had,h₂,hx,hdx,fun i h => ⟨h₃ i h,h₄ i h⟩,
    fun p hp => inject_mod _ (shifted_distinct g A C S ha hb hu)
      (fun h => hp (h.trans (dvd_mul_left ..)))⟩
  have hm : (slots g S).card = S.card*(12*g) := by
    rw [slots,card_product,Nat.card_Ioc,show 16*g-4*g = 12*g by omega]
  have hq : ∏ i ∈ S, dilation A i ≤ (F^3)^S.card := by
    simpa using prod_le_prod (s := S) (f := dilation A) (g := fun _ => F^3) hqq
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hA hq)
    (differences_le _ _ _ (by positivity) hr)) (second_bound g F _ _ hg rfl hs hm)

end PrimePowersLambert
