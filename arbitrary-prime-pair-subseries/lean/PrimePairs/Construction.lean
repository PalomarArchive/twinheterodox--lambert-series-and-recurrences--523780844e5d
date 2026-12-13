module

public import PrimePairs.Network

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

abbrev First (K J : ℕ) := Rows K J Bool
abbrev Second (K J B : ℕ) := Rows K J (Fin (4*B))
variable {K J H B M b L : ℕ} {E : Set ℕ}

def assemble (hK : K < H) (hB : (H+1)^(K*J) ≤ B) (hM : 0 < M) :
    Network (First K J) (Second K J B) K H M := by
  let d := Inner.lines K J H
  let A := d.stride (Icc 1 H) M
  let q := Outer.lines K J H A B
  let T := nextShifts d A H
  let W := q.stride T (A*d.modulus A)
  have inner : d.Ready (Icc 1 H) A :=
    ArrayData.ready (Inner.first hK) (fun _ h => (mem_Icc.mp h).1) hM
  have ha : H < A := inner.small _ (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have ht : ∀ h ∈ T, 0 < h := by
    intro h hh
    obtain ⟨k,hk,hv⟩ := mem_biUnion.mp hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact Nat.add_pos_left (mem_Icc.mp hk).1 _
  have hdiv : A*d.modulus A ∣ W := ArrayData.multiple ..
  exact ⟨d,q,A,W,ArrayData.multiple ..,(dvd_mul_right ..).trans hdiv,(dvd_mul_left ..).trans hdiv,
    inner,ArrayData.ready (Outer.first ..) ht (Nat.mul_pos inner.positive (d.mod_pos _)),
    fun _ hk hh => Inner.inject hk hh,
    fun _ hk hh i => Outer.inject hk hh ha ((Inner.bound hK hh i).le.trans hB)⟩

theorem feasible (hK : K < H) (hB : (H+1)^(K*J) ≤ B) (hM : 0 < M)
    (hJ : 2*b*K^2*3^J < 4^J) :
    let s := assemble hK hB hM
    (b^K)^Fintype.card (Slots K (s.d.shift s.A) (s.q.shift s.W)) <
      2^Fintype.card (First K J × Second K J B) := by
  let s := assemble hK hB hM
  exact records hK hJ hB s.A s.W

theorem obstruction (hb : 2 ≤ b) (h : ∃ w : ℤ, (L:ℝ)*lambert b E = w)
    (hE : ∀ a ∈ E, a.primeFactors.card ≤ 2)
    (hK : K < H) (hB : (H+1)^(K*J) ≤ B) (hM : 0 < M)
    (hJ : 2*b*K^2*3^J < 4^J)
    (hs : let s := assemble hK hB hM
      ∀ r, ∀ x : First K J × Second K J B → Bool,
        ∃ n, n ≡ r [MOD s.step] ∧ ∀ a m, s.Fit n a m →
          ∀ t, |late b L K E (m t) - (if x t then 1/2 else 0)| < 1/4) : False := by
  let s := assemble hK hB hM
  obtain ⟨r,hr⟩ := s.align
  apply twoLayers hb h hE (s.d.den s.A) (s.q.den s.W) (s.d.shift s.A) (s.q.shift s.W)
    (fun i => (s.d.pos s.A i).ne') (fun j => (s.q.pos s.W j).ne') s.sep (feasible hK hB hM hJ)
  intro x
  obtain ⟨n,hn,hx⟩ := hs r x
  obtain ⟨a,m,hm⟩ := hr n hn
  exact ⟨m,a,n,fun i j k hk => hm.early i j (mem_Icc.mpr ⟨by omega,by omega⟩),hx a m hm⟩

end PrimePairs
