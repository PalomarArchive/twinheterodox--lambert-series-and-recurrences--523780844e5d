module

public import LambertVariation.Movement

@[expose] public section
noncomputable section
namespace LambertVariation.Walk
open Finset Real Sieve
open scoped Classical

variable {s g d v A B r w h n u x q L e m : ℕ} {X : ℝ} {E : Finset ℕ} {f : ℕ → ℤ}

def extra (f : ℕ → ℤ) (x w : ℕ) := contribution f (x*w) - contribution f x

theorem unwind (hw : 0 < w) (hc : x.Coprime w) (f : ℕ → ℤ) :
    extra f x w = ∑ v ∈ w.divisors.erase 1, ∑ d ∈ x.divisors, f (v*d) := by
  rw [extra,contribution,contribution,mul_comm x w,Cube.divisor_sum hc.symm,
    ← add_sum_erase _ _ (Nat.one_mem_divisors.mpr hw.ne')]
  simp

theorem exposed (hp : A.Prime) (hc : A.Coprime x) (v : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ (A*x).divisors, f (v*d) =
      (∑ d ∈ x.divisors, f (v*d)) + ∑ d ∈ x.divisors, f (v*(A*d)) := by
  rw [Cube.divisor_sum hc,hp.divisors,sum_pair hp.ne_one.symm]
  simp

theorem exchange (hw : 0 < w) (hc : g.Coprime w) (hg : g = A*(B*(e*m)))
    (ha : A.Prime) (hb : B.Prime) (h₁ : A.Coprime (e*m)) (h₂ : B.Coprime (e*m))
    (hm : e.Coprime m)
    (ht : ∀ v ∈ w.divisors, 1 < v → ∀ r ∈ e.divisors, (L:ℤ) ∣
      ∑ z ∈ m.divisors, (f (r*A*v*z)-f (r*B*v*z))) :
    extra f (B*(e*m)) w ≡ extra f (A*(e*m)) w [ZMOD (L:ℤ)] := by
  have hd : B*(e*m) ∣ g := hg ▸ dvd_mul_left _ _
  have hd' : A*(e*m) ∣ g := by rw [hg,mul_left_comm A B (e*m)];exact dvd_mul_left ..
  rw [Int.modEq_iff_dvd,unwind hw (hc.of_dvd_left hd'),unwind hw (hc.of_dvd_left hd),
    ← sum_sub_distrib]
  apply dvd_sum
  intro v hv
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  have hh := Nat.pos_of_mem_divisors hv
  rw [exposed ha h₁,exposed hb h₂,add_sub_add_left_eq_sub,← sum_sub_distrib,
    Cube.divisor_sum hm]
  apply dvd_sum
  intro r hr
  convert ht v hv (by omega) r hr using 2
  congr 2 <;> ring

theorem Changes.ordered (t : Changes f q h X E) (hl : 0 < L) (hm : m=q^(L-1))
    (ha : A.Prime) (hb : B.Prime) (he : A ≡ B [MOD h]) (hg : g = A*(B*(e*m)))
    (h₁ : A.Coprime (e*m)) (h₂ : B.Coprime (e*m)) (hc : e.Coprime m)
    (h₃ : g.Coprime w) (hw : w=(n+s)/g) (hw' : 0 < w)
    (hs : (↑(q*(n+s)):ℝ) ≤ X)
    (hn : ¬hits s g A B E n) (hn' : ¬hits s g B A E n) :
    extra f (B*(e*m)) w ≡ extra f (A*(e*m)) w [ZMOD (L:ℤ)] := by
  refine exchange hw' h₃ hg ha hb h₁ h₂ hc ?_
  intro v hv hv' r hr
  rw [hm]
  apply box t.basic hl
  intro z hz
  rw [← hm] at hz
  have hd : r*z ∣ e*m := Nat.mul_dvd_mul (Nat.mem_divisors.mp hr).1 (Nat.mem_divisors.mp hz).1
  have h₄ : r*z*A ∣ g := by
    rw [hg,mul_comm (r*z)]
    exact Nat.mul_dvd_mul_left _ (hd.trans (dvd_mul_left ..))
  have h₅ : r*z*B ∣ g := by
    rw [hg,mul_comm (r*z)]
    exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_mul_left ..)
  have h₆ : r*z ∈ g.divisors := Nat.mem_divisors.mpr ⟨(dvd_mul_right ..).trans h₄,by
    rw [hg]
    exact (mul_pos ha.pos (mul_pos hb.pos (mul_pos
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2)
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hz).2)))).ne'⟩
  rw [show r*A*v*z=r*z*A*v by ring,show r*B*v*z=r*z*B*v by ring]
  exact t.compare ha.pos hb.pos he h₆ (hw ▸ hv) hv' hs h₄ h₅ hn hn'

end LambertVariation.Walk
