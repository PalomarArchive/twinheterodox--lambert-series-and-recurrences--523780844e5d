module

public import LambertVariation.Primes

@[expose] public section
noncomputable section
namespace LambertVariation.Mirror
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {R : ℕ}

def pack (R : ℕ) (v : ι → ℕ) :=
  Nat.ofDigits R (List.ofFn (v ∘ (Fintype.equivFin ι).symm))
theorem unpack (hR : 1 < R) (v w : ι → ℕ) (hv : ∀ i, v i < R) (hw : ∀ i, w i < R)
    (he : pack R v = pack R w) : v = w := by
  have bound (u : ι → ℕ) (hu : ∀ i, u i < R) :
      ∀ a ∈ List.ofFn (u ∘ (Fintype.equivFin ι).symm), a < R := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    apply hu
  have h := List.ofFn_injective (Nat.ofDigits_inj_of_len_eq hR
    (by simp only [List.length_ofFn]) (bound v hv) (bound w hw) he)
  exact (Fintype.equivFin ι).symm.surjective.injective_comp_right h

theorem pack_linear (R k : ℕ) (v w : ι → ℕ) :
    pack R (fun i => k * v i + w i) = k * pack R v + pack R w := by
  have aux (n : ℕ) (u z : Fin n → ℕ) :
      Nat.ofDigits R (List.ofFn fun i => k * u i + z i) =
        k * Nat.ofDigits R (List.ofFn u) + Nat.ofDigits R (List.ofFn z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.ofFn_succ,Nat.ofDigits_cons]
      rw [ih (fun i => u i.succ) (fun i => z i.succ)]
      ring
  exact aux _ (v ∘ (Fintype.equivFin ι).symm) (w ∘ (Fintype.equivFin ι).symm)

variable {K J m i j d : ℕ}

def offset (K R x : ℕ) := x^2+(K+1)*(R-x)
def digit (K R j x : ℕ) := j*x + offset K R x

theorem reflect (he : d+j=K+1) (h : d ≤ R) {x : ℕ} (hx : x ≤ d) :
    digit K R j (d-x) = digit K R j x := by
  unfold digit offset
  zify [hx,show d-x ≤ R by omega,show x ≤ R by omega]
  have hz : (d:ℤ)+j=K+1 := by exact_mod_cast he
  linear_combination ((d:ℤ)-2*x) * hz

theorem increasing (hj : K+1 ≤ j) {x y : ℕ} (h : x < y) (hy : y ≤ R) :
    digit K R j x < digit K R j y := by
  unfold digit offset
  nlinarith [Nat.mul_sub_left_distrib (K+1) R x,Nat.mul_sub_left_distrib (K+1) R y,
    show (K+1)*(R-x)+(K+1)*x=(K+1)*R by rw [← mul_add,Nat.sub_add_cancel (by omega)],
    show (K+1)*(R-y)+(K+1)*y=(K+1)*R by rw [← mul_add,Nat.sub_add_cancel hy]]

theorem compressed (he : d+j=K+1) (h : d ≤ R) (h' : R ≤ 2*d) (hd : 1 ≤ d) :
    8*(univ.image (fun x : Fin (R+1) => digit K R j x)).card ≤ 7*(R+1) := by
  have hs : univ.image (fun x : Fin (R+1) => digit K R j x) ⊆
      (Icc ((d+1)/2) R).image (digit K R j) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    by_cases hx : (d+1)/2 ≤ x.val
    · exact mem_image.mpr ⟨x.val,mem_Icc.mpr ⟨hx,by omega⟩,rfl⟩
    exact mem_image.mpr ⟨d-x.val,mem_Icc.mpr (by omega),reflect he h (by omega)⟩
  have hc := (card_le_card hs).trans card_image_le
  rw [Nat.card_Icc] at hc
  omega

abbrev Pos (m J : ℕ) := Fin m × Fin J
def size (i : ℕ) := 2^(i+1)
abbrev Rows (m J : ℕ) := (i : Pos m J) → Fin (size i.1.val+1)
def height (K : ℕ) := Nat.log 2 K + 1
abbrev copies (K : ℕ) := 64*height K
abbrev Table (K : ℕ) := Rows (height K) (copies K)
def number (K : ℕ) := Fintype.card (Table K)

def first (R : ℕ) (x : Table K) := pack R (fun i => (x i).val)
def second (R : ℕ) (x : Table K) := pack R (fun i => offset K (size i.1.val) (x i))
def proj (R j : ℕ) (x : Table K) := j*first R x + second R x

theorem compress (R : ℕ) (hj : j ∈ Icc 1 K) :
    8^copies K*(univ.image (proj (K:=K) R j)).card ≤ 7^copies K*number K := by
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  let d := K+1-j
  let k : Fin (height K) := ⟨Nat.log 2 d,Nat.lt_succ_of_le (Nat.log_mono_right (by omega))⟩
  let f := fun (i : Pos (height K) (copies K)) (x : Fin (size i.1.val+1)) =>
    digit K (size i.1.val) j x
  let s := fun i => univ.image (f i)
  have hsub : univ.image (proj (K:=K) R j) ⊆ (Fintype.piFinset s).image (pack R) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨fun i => f i (x i),
      Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem _ (mem_univ _)),
      pack_linear R j (fun i => (x i).val) (fun i => offset K (size i.1.val) (x i))⟩
  have hw (n : ℕ) : (∏ i : Pos (height K) (copies K), if k = i.1 then n else 1) = n^copies K := by
    rw [Fintype.prod_prod_type]
    change (∏ t : Fin (height K), ∏ _ : Fin (copies K), if k = t then n else 1) = _
    simp only [prod_const,card_univ,Fintype.card_fin,ite_pow,one_pow]
    exact Fintype.prod_ite_eq k (fun _ => n^copies K)
  have hc := (card_le_card hsub).trans card_image_le
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [number,Fintype.card_piFinset,Fintype.card_pi,← hw 8,← hw 7,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod
  intro i _
  rw [Fintype.card_fin]
  by_cases e : k = i.1
  · rw [ite_eq_left e,ite_eq_left e]
    have h1 : d ≤ size k.val := (Nat.lt_pow_succ_log_self (by decide : 1<2) d).le
    have h2 : size k.val ≤ 2*d := by
      rw [size,pow_succ,mul_comm];exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))
    rw [e] at h1 h2
    exact compressed (by omega : d+j=K+1) h1 h2 (by omega)
  · simp only [ite_eq_right e,one_mul]
    exact card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])

end LambertVariation.Mirror
