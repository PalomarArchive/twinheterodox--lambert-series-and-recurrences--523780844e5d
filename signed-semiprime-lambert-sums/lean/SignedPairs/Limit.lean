module

public import SignedPairs.Early
public import SignedPairs.Exact
public import SignedPairs.Costs

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords PrimeWords.Screen
namespace Grid

variable {s K D L H : ℕ} (G : Grid s K D L H)
variable {G} {X c T J Y n k : ℕ} {M : Fin D → ℕ} {m : Fin D → Fin s → ℕ}


def span (J c K : ℕ) := 400*(J+c+K+2)

def cost (C J c K : ℕ) := 2*C*(span J c K)^2

variable {f : ℕ → ℤ} {C t d : ℕ}

theorem row (b : G.Budget c X T J) (w : G.Test c X J Y M n m)
    (h : G.Place X M) (hc : ∀ i, #(M i).primeFactors ≤ T)
    (hf : Supported f) (hm : Bounded f C) (ht : 0 < t) (i : Fin D)
    (hl : Mild f (c*M i) Y (C*t^(d-1))) (l : ℕ) :
    |weighted G.A.r.ε (m i) (contribution f) (K+1+l) -
        (if l = 0 then contribution f (c*M i) else 0)| ≤
      (((if l = 0 then cost C J c K*t^(d-1) else 0) +
        s*(cost C J c K*(l+1)^2) : ℕ):ℤ) := by
  apply PrimeWords.one_row G.A.r (fun j => contribution f (m i j+(K+1+l)))
  · intro j hj
    have hg := w.rest b h hc (k:=K+1+l) (i:=i) (j:=j) (by omega)
      (fun he => hj ⟨by have := he.1; omega,he.2⟩)
    have he : #(m i j+(K+1+l)).primeFactors+1 ≤ span J c K*(l+1) := by
      unfold span
      nlinarith
    apply (hf.bound hm _).trans
    apply Int.ofNat_le.mpr
    apply (Nat.mul_le_mul_right C (Nat.pow_le_pow_left he 2)).trans
    unfold cost
    rw [mul_pow]
    nlinarith only [Nat.zero_le (C * span J c K ^ 2 * (l + 1) ^ 2)]
  · rintro rfl
    rw [Nat.add_zero]
    obtain ⟨r,he,co,hr,hp⟩ := w.split b h i
    rw [he]
    apply (hf.error hm (Nat.mul_pos b.center (h.far i).1) hl hr co).trans
    apply Int.ofNat_le.mpr
    have hh : #r.primeFactors+1 ≤ span J c K := by unfold span;omega
    have hv : #r.primeFactors ≤ span J c K^2 :=
      (Nat.le_succ _).trans (hh.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _))
    have hx : (#r.primeFactors+1)^2*C ≤ (span J c K)^2*C*t^(d-1) :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos ht _))
    refine (Nat.add_le_add hx (Nat.mul_le_mul_right _ hv)).trans (le_of_eq ?_)
    unfold cost
    ring

theorem compare {n' : ℕ} {m' : Fin D → Fin s → ℕ} {Y' b : ℕ} {M' : Fin D → ℕ}
    (hh : G.Budget c X T J)
    (w : G.Test c X J Y M n m) (w' : G.Test c X J Y' M' n' m')
    (h : G.Place X M) (h' : G.Place X M')
    (hc : ∀ i, #(M i).primeFactors ≤ T) (hc' : ∀ i, #(M' i).primeFactors ≤ T)
    (hf : Supported f) (hm : Bounded f C) (ht : 0 < t) (i : Fin D)
    (hl : Mild f (c*M i) Y (C*t^(d-1))) (hl' : Mild f (c*M' i) Y' (C*t^(d-1)))
    (hb : 2 ≤ b) (ha : AllWhole b (contribution f)) (he : G.record f b n = G.record f b n') :
    ∃ z : ℤ, |(b:ℝ)^(K+1)*z - (↑(contribution f (c*M i)-contribution f (c*M' i)):ℝ)| ≤
      2*(cost C J c K:ℝ)*((t:ℝ)^(d-1)+s*price 2) := by
  let B := cost C J c K
  obtain ⟨x,hx⟩ := w.rows
  obtain ⟨x',hx'⟩ := w'.rows
  have hw := clear_early hb (ha.weighted_diff G.A.r.ε (m i) (m' i)) (fun _ hk hk' =>
    early hx hx' hf he i hk hk')
  suffices ∃ z : ℤ, |(b:ℝ)^(K+1)*z - (↑(contribution f (c*M i)-contribution f (c*M' i)):ℝ)| ≤
      ↑(2*(B*t^(d-1)):ℕ)+(↑(2*(s*B):ℕ):ℝ)*price 2 by
    obtain ⟨z,hz⟩ := this
    refine ⟨z,hz.trans (le_of_eq ?_)⟩
    unfold B
    push_cast
    ring
  apply hw.close hb (fun k _ hu => ite_eq_left hu)
  intro l
  have hu := row hh w h hc hf hm ht i hl l
  have hv := row hh w' h' hc' hf hm ht i hl' l
  have hab := (abs_sub _ _).trans (add_le_add hu hv)
  simp only [ite_eq_right (show ¬K+1+l ≤ K by omega)]
  convert hab using 1
  · split <;> ring
  · unfold B
    split <;> push_cast <;> ring

end Grid

end SignedPairs
