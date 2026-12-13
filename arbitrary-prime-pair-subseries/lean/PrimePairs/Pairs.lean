module

public import PrimePairs.Infinite

@[expose] public section
noncomputable section
namespace PrimePairs
open scoped Classical

def pairSet (A : Set (ℕ × ℕ)) :=
  ∀ x ∈ A, Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1 < x.2

def pairSum (b : ℕ) (A : Set (ℕ × ℕ)) : ℝ :=
  ∑' x : A, 1/((b:ℝ)^(x.val.1*x.val.2)-1)

theorem product_injective {A : Set (ℕ × ℕ)} (ha : pairSet A) :
    Set.InjOn (fun x : ℕ × ℕ => x.1*x.2) A := by
  intro x hx z hz he
  obtain ⟨hp,hq,hl⟩ := ha x hx
  obtain ⟨hr,hs,hm⟩ := ha z hz
  change x.1*x.2 = z.1*z.2 at he
  have h₁ := hp.dvd_mul.mp (show x.1 ∣ z.1*z.2 by rw [← he];exact dvd_mul_right ..)
  rcases h₁ with h|h
  · have h' := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    rw [← h'] at he
    exact Prod.ext h' (Nat.eq_of_mul_eq_mul_left hp.pos he)
  have h' := (Nat.prime_dvd_prime_iff_eq hp hs).mp h
  rw [← h',mul_comm z.1] at he
  have := Nat.eq_of_mul_eq_mul_left hp.pos he
  omega

theorem pairIrrational {A : Set (ℕ × ℕ)} (ha : pairSet A) (hi : A.Infinite) {b : ℕ}
    (hb : 2 ≤ b) : Irrational (pairSum b A) := by
  let u := fun x : ℕ × ℕ => x.1*x.2
  let E := u '' A
  have hj := product_injective ha
  have he : Graph E := by
    rintro m ⟨x,hx,rfl⟩
    obtain ⟨hp,hq,hl⟩ := ha x hx
    exact ⟨x.1,x.2,hp,hq,hl.ne,rfl⟩
  have h : pairSum b A = lambert b E := by
    let f := fun n : ℕ => 1/((b:ℝ)^n-1)
    let e : A ≃ E := Set.BijOn.equiv u hj.bijOn_image
    exact (e.tsum_eq (fun x : E => f x)).trans (tsum_subtype E f)
  rw [h]
  exact irrational he (hi.image hj) hb

theorem baseTwo {E : Set ℕ} (h : Graph E) (hi : E.Infinite) :
    Irrational (lambert 2 E) := irrational h hi (by decide)

end PrimePairs
