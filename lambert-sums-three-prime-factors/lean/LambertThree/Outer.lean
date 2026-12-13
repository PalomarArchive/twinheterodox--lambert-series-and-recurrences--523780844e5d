module

public import LambertThree.Reflection

@[expose] public section
noncomputable section
namespace LambertThree.Box
open PrimePairs Finset
open scoped Classical

variable {K H U A W C h k e x y : ℕ}

abbrev Third (K C : ℕ) := Rows K K (Cube C)
def radix (A W C U : ℕ) := 2+cap A W C+U*cap A W C+cap A W C*(U+cap A W C)
def lines (K A W C U : ℕ) : ArrayData (Third K C) :=
  ⟨code (radix A W C U) (fun _ => key A W),
   code (radix A W C U) (fun t z => (cap A W C-key A W z)*(t+key A W z))⟩

theorem rad (A W C U : ℕ) : 1 < radix A W C U := by unfold radix;omega

theorem digit_lt (hh : h ≤ U) {t : ℕ} (ht : t ≤ U) (z : Cube C) :
    digit A W h t z < radix A W C U := by
  have hr := bound A W z
  have h₁ := Nat.mul_le_mul hh hr
  have h₂ := Nat.mul_le_mul (Nat.sub_le (cap A W C) (key A W z)) (Nat.add_le_add ht hr)
  unfold digit radix
  omega

theorem first (K U : ℕ) (ha : 16*C < A) (hw : A*(16*C) < W) :
    Function.Injective (lines K A W C U).u := by
  refine code_inj (f:=fun _ => key (C:=C) A W) (rad A W C U) ?_ ?_
  · intro t ht z
    have := bound A W z
    unfold radix
    omega
  exact fun _ _ => inj ha hw

theorem u_bound (U A W : ℕ) (z : Third K C) :
    (lines K A W C U).u z < (radix A W C U)^(K*K) := by
  refine code_lt (f:=fun _ => key (C:=C) A W) (rad A W C U) ?_ z
  intro t ht i
  have := bound A W i
  unfold radix
  omega

theorem repr (z : Third K C) : (lines K A W C U).proj h z = code (radix A W C U) (digit A W h) z :=
  combine _ h (fun _ => key A W) (fun t i => (cap A W C-key A W i)*(t+key A W i)) z

theorem proj_bound (hk : K ≤ U) (hh : h ≤ U) (z : Third K C) :
    (lines K A W C U).proj h z < (radix A W C U)^(K*K) := by
  rw [repr]
  exact code_lt (rad ..) (fun _ ht => digit_lt hh (by omega)) z

theorem inject (hk : K < k) (hh : h ≤ U) (hU : K ≤ U)
    (ha : 16*C < A) (hw : A*(16*C) < W) (hd : A ∣ W)
    (he : h ≡ k [MOD A]) (hk' : k < A) :
    Function.Injective ((lines K A W C U).proj h) := by
  rw [funext (repr (K:=K) (C:=C) (A:=A) (W:=W) (U:=U))]
  exact code_inj (rad ..) (fun _ ht => digit_lt hh (by omega))
    (fun _ ht => unique ha hw hd he (by omega) hk')

theorem early (hk : k < K) (he : e < C) (hx : x < C) (hy : y < C) (U A W R : ℕ) :
    4^K*(univ.image ((lines K A W C U).shift R (k+1+box A W e x y))).card ≤
      3^K*Fintype.card (Third K C) := by
  refine (Nat.mul_le_mul_left _ (ArrayData.shift_image ..)).trans ?_
  rw [funext (repr (K:=K) (C:=C) (A:=A) (W:=W) (U:=U))]
  exact compress _ _ ⟨k,hk⟩ (compressed _ _ _ he hx hy)

end LambertThree.Box
