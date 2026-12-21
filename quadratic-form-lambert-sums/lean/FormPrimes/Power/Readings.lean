module

public import FormPrimes.Power.Difference

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

variable {a g : ℕ → ℤ} {b r L u w m J v j k : ℕ} {P : Finset ℕ}

def Killed (P : Finset ℕ) (r b i n : ℕ) :=
  ∃ S ⊆ P, S.card = i ∧ ∀ p ∈ S, Exact n p (r*b)

theorem Orbit.kill (h : Orbit g P r L) (hb : 2 ≤ b) (hu : 0 < u)
    (hl : u ≤ L) (he : Killed P r b j u) :
    (b:ℤ)^j ∣ contribution g u := by
  obtain ⟨S,hs,rfl,hS⟩ := he
  exact h.forced (by omega) hs hu hl hS

def offset (u v r b j k : ℕ) := (v^(r*b))^k*(u+j) - j

theorem offset_eq (hv : 0 < v) (u r b j k : ℕ) :
    offset u v r b j k + j = (v^(r*b))^k*(u+j) :=
  Nat.sub_add_cancel ((Nat.le_add_left ..).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (pow_pos hv _) _)))

structure Response (a g : ℕ → ℤ) (P : Finset ℕ) (r b L u w J j : ℕ) : Prop where
  pair : Pair a g b u w (4*J) j
  left : u+4*J ≤ L
  right : w+4*J ≤ L
  vanish : ∀ i, 0 < i → i ≤ 4*J → i ≠ j →
    Killed P r b i (u+i) ∧ Killed P r b i (w+i)

theorem Response.answer (R : Response a g P r b L u w J j) (h : Orbit g P r L)
    (hb : 2 ≤ b) (hj : 0 < j) (hJ : j ≤ J) :
    (b:ℤ)^j ∣ contribution g (u+j) - contribution g (w+j) := by
  apply R.pair.read hb hj (by omega)
  intro i hi hi' he
  obtain ⟨h1,h2⟩ := R.vanish i hi hi' he
  exact dvd_sub (h.kill hb (by omega) (by have := R.left; omega) h1)
    (h.kill hb (by omega) (by have := R.right; omega) h2)

theorem Orbit.returned (h : Orbit g P r L) (hv : PrimeProduct P v)
    (hb : 2 ≤ b) (hj : 0 < j) (hJ : j ≤ J)
    (hR : ∀ k, 0 < k → k ≤ j →
      Response a g P r b L (offset u v r b j k) (offset w v r b j k) J j) :
    (b:ℤ)^j ∣ contribution g (u+j) - contribution g (w+j) := by
  have hm := hR j hj le_rfl
  refine h.interpolate hv (by omega) (by omega) ?_ ?_ ?_
  · rw [← offset_eq hv.1]
    have := hm.left
    omega
  · rw [← offset_eq hv.1]
    have := hm.right
    omega
  intro k hk hk'
  rw [← offset_eq hv.1,← offset_eq hv.1]
  exact (hR k hk hk').answer h hb hj hJ

theorem Orbit.contradiction (h : Orbit g P r L) (hv : PrimeProduct P v)
    (hb : 2 ≤ b) (hm : 0 < m) (hJ : m ≤ J) (hA : Pair a g b u w J m)
    (hR : ∀ j, 0 < j → j ≤ J → j ≠ m → ∀ k, 0 < k → k ≤ j →
      Response a g P r b L (offset u v r b j k) (offset w v r b j k) J j)
    (hC : ¬(b:ℤ)^m ∣ contribution g (u+m) - contribution g (w+m)) : False :=
  hC (hA.read hb hm hJ (fun j hj hj' he => h.returned hv hb hj hj' (hR j hj hj' he)))

end PowerClasses
