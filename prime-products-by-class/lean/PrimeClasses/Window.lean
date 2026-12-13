module

public import PrimeClasses.Dilations

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
open PrimeProducts (Node den off shift modulus mod_step omega_bound)
variable {ι : Type} {C : ι → Set ℕ} {U : Finset ι} {A : Finset ℕ}
variable {S : Finset Node} {K J D a B R n Y L T H : ℕ} {c : Node}
variable {w u M : ι → ℕ} {m : Node → ℕ}

def target (w : ι → ℕ) (T : ℕ) (i : ι) := if w i = 0 then 0 else T^w i

theorem factor_prod (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (i : ι) :
    counts C (x*y) i ≤ counts C x i + counts C y i := by
  unfold counts factors
  rw [Nat.primeFactors_mul hx hy,filter_union]
  exact card_union_le ..

theorem Fit.small (h : Fit C S K J D a n M m) {t : Node} (ht : t ∈ S)
    {k : ℕ} (hk : K < k) (hn : n+(K+1) ≡ H [MOD D.factorial])
    {p : ℕ} (pp : p.Prime) (hd : p ≤ D) :
    p ∣ m t+k ↔ p ∣ H+(k-(K+1)) := by
  have hh := (Nat.Prime.dvd_factorial pp).mpr hd
  have hv : shift D a t k ≡ k [MOD D.factorial] := by
    apply (mod_step _ _ _).trans
    simpa using h.frame.res.mul_left k
  have hz : n+shift D a t k ≡ H+(k-(K+1)) [MOD D.factorial] := by
    apply (hv.add_left n).trans
    convert hn.add_right (k-(K+1)) using 1
    omega
  rw [← h.affine ht hk] at hz
  rw [← hz.dvd_iff hh,pp.dvd_mul]
  exact (or_iff_right (fun he => (h.frame.den_rough t p pp he).not_ge hd)).symm

theorem Fit.window [Fintype ι] (h : Fit C S K J D a n M m) (hm : Marks S K J D a B R)
    (hc : c ∈ S) (hn : n+(K+1) ≡ H [MOD D.factorial])
    (hr : R ∣ n + shift D a c (K+1)) (hR : R ≠ 0) (hH : 0 < H)
    (hd : H ≤ D) (hs : H+J ≤ 2^L) (hl : 2*L ≤ J) (ht : 2*L ≤ T)
    (hU : ∀ i, 0 < w i ↔ i ∈ U) (hrc : counts C R = target w T) (hh : counts C H = u)
    (ha : Covers C U D Y A) (hy : n ≤ Y^2)
    (hg : ∀ t ∈ S, ∀ k, K < k → k ≤ J → n + shift D a t k ≤ Y^2 ∧
       Good A (modulus S D a * R * D.factorial) (n + shift D a t k) L) :
    Window C S c K J Y m ∧ Tuned w u (counts C (m c+(K+1))) T := by
  let W := modulus S D a * R * D.factorial
  have good (t) (hi : t ∈ S) k (hk : K < k) (hj : k ≤ J) :
      m t+k ≤ Y^2 ∧ Good A W (m t+k) L := by
    obtain ⟨hx,hg'⟩ := hg t hi k hk hj
    rw [← h.affine hi hk] at hx hg'
    have hp := h.frame.den_pos t
    exact ⟨(Nat.le_mul_of_pos_left _ hp).trans hx,hg'.sub (dvd_mul_left ..)
      (mul_ne_zero hp.ne' (by omega))⟩
  have step (t) (hi : t ∈ S) k (hk : K < k) (hj : k ≤ J)
      (p) (hp : p ∈ (m t+k).primeFactors) (hw : p ∣ W) :
      (p ∣ R ∧ t=c ∧ k=K+1) ∨ p ∣ H+(k-(K+1)) := by
    obtain ⟨pp,hv,_⟩ := Nat.mem_primeFactors.mp hp
    rcases pp.dvd_mul.mp hw with hh'|hh'
    · rcases pp.dvd_mul.mp hh' with hd'|hd'
      · exact (h.avoid hi hk hj pp hd' hv).elim
      exact Or.inl ⟨hd',(h.mark hm hc hi hk hj hr p pp hd').mp hv⟩
    exact Or.inr ((h.small hi hk hn pp ((Nat.Prime.dvd_factorial pp).mp hh')).mp hv)
  have hκ : K < K+1 := by omega
  have hj := h.frame.range
  obtain ⟨hsize,hgood⟩ := good c hc _ hκ hj
  have key (p) (hp : p ∈ (m c+(K+1)).primeFactors) (hw : p ∣ W) : p ∣ R ∨ p ∣ H := by
    simpa using step c hc _ hκ hj p hp hw
  have low (i) : counts C R i ≤ counts C (m c+(K+1)) i :=
    monotone_counts (by omega) (fun p pp hv => (h.mark hm hc hc hκ hj hr p pp hv).mpr ⟨rfl,rfl⟩) _
  refine ⟨⟨?_,fun _ hk hk' _ hi _ hj' => h.early hk hk' hi hj',?_⟩,?_,?_,?_⟩
  · intro t hi
    have := Nat.le_mul_of_pos_left (m t) (h.frame.den_pos t)
    have := h.start t hi
    omega
  · intro t hi k hk hk' hne i
    have he : 0 < H+(k-(K+1)) := by omega
    have ho := omega_bound _ L he (by omega)
    refine (le_count C _ i).trans (((good t hi k hk hk').2.bound
      (E:=(H+(k-(K+1))).primeFactors) ?_).trans (by omega))
    intro p hp hw
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (step t hi k hk hk' p hp hw).resolve_left (fun hv => hne hv.2),he.ne'⟩
  · intro i hi
    rw [← hh]
    refine le_antisymm (card_le_card ?_) (monotone_counts (by omega) ?_ i)
    · intro p hp
      obtain ⟨hx,hc'⟩ := mem_filter.mp hp
      obtain ⟨pp,hv,_⟩ := Nat.mem_primeFactors.mp hx
      suffices p ∣ H from mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,this,hH.ne'⟩,hc'⟩
      by_cases hd' : p ≤ D
      · simpa using (h.small hc hκ hn pp hd').mp hv
      have hw := hgood.scarce ha hsize i (fun hu => (hU i).mpr hu |>.ne' <| hi) p hp (lt_of_not_ge hd')
      refine (key p hx hw).resolve_left fun hv' => ?_
      have hpos : 0 < counts C R i :=
        card_pos.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,hv',hR⟩,hc'⟩⟩
      simp [hrc,target,hi] at hpos
    intro p pp hv
    exact (h.small hc hκ hn pp ((Nat.le_of_dvd hH hv).trans hd)).mpr (by simpa using hv)
  · intro i hi
    simpa [hrc,target,hi.ne'] using low i
  intro i hi
  have h₁ := hgood.extra (C:=C) (mul_ne_zero hR hH.ne') (fun p hp hw =>
    (Nat.prime_of_mem_primeFactors hp).dvd_mul.mpr (key p hp hw)) i
  have h₂ := factor_prod (C:=C) R H hR hH.ne' i
  rw [hrc,target,ite_eq_right hi.ne'] at h₂
  have h₃ := (le_count C H i).trans (omega_bound _ L hH (by omega))
  omega

end PrimeClasses
