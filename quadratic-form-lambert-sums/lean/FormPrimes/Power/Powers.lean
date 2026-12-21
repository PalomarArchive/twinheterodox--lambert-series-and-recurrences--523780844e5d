module

public import FormPrimes.Power.Lines
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace PowerClasses.Lines
open Finset
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] {a h : F} {D E n : ℕ}

def coset (a : F) (n : ℕ) :=
  (univ.erase (0:F)).image fun x => a*x^n

theorem member {z : F} : z ∈ coset a n ↔ ∃ x : F, x ≠ 0 ∧ a*x^n = z := by
  simp [coset]

theorem lots (ha : a ≠ 0) (hn : 0 < n) :
    Fintype.card F ≤ 2*n*(coset a n).card := by
  have hh : (univ.erase (0:F)).card ≤ n*(coset a n).card := by
    apply card_le_mul_card_image
    intro b _
    let p := Polynomial.nthRoots n (b/a)
    refine le_trans (b:=p.toFinset.card) (card_le_card ?_) ?_
    · intro x hx
      have h := (mem_filter.mp hx).2
      rw [Multiset.mem_toFinset,Polynomial.mem_nthRoots hn,eq_div_iff ha,mul_comm]
      exact h
    exact p.toFinset_card_le.trans (Polynomial.card_roots_X_pow_sub_C hn _)
  rw [card_erase_of_mem (mem_univ _),card_univ] at hh
  have := Fintype.one_lt_card (α:=F)
  rw [mul_assoc]
  omega

theorem rich_cosets (ha : a ≠ 0) (hh : h ≠ 0) (hn : 0 < n)
    (R : ℕ) (hR : 4*(2*n)^4*(R+1) < Fintype.card F) :
    ∃ w ∈ coset a n ×ˢ coset h n, R < ((coset (1:F) n ×ˢ coset 1 n).filter (onLine w)).card := by
  let q := Fintype.card F
  let d := 2*n
  have hq : 0 < q := Fintype.card_pos
  have hd : 0 < d := by unfold d; positivity
  have hu := lots (F:=F) one_ne_zero hn
  have hx := Nat.mul_le_mul hu hu
  rw [mul_mul_mul_comm] at hx
  have hy := Nat.mul_le_mul (lots ha hn) (lots hh hn)
  rw [mul_mul_mul_comm] at hy
  apply rich
  · rw [card_product]
    apply le_of_mul_le_mul_left _ (Nat.mul_pos hd hd)
    refine le_trans ?_ hx
    have hl : 2*(d*d)*R ≤ q := by
      refine le_trans ?_ hR.le
      rw [← sq]
      change 2*d^2*R ≤ 4*d^4*(R+1)
      gcongr <;> omega
    change d*d*(2*q*R) ≤ q*q
    convert Nat.mul_le_mul_left q hl using 1
    ring
  rw [card_product,card_product]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((d*d)*(d*d)))
  have he := Nat.mul_le_mul hy hx
  rw [mul_mul_mul_comm (d*d)] at he
  refine lt_of_lt_of_le ?_ he
  have hl := (Nat.le_mul_of_pos_right (4*d^4) (by omega : 0 < R+1)).trans_lt hR
  change d*d*(d*d)*(4*q^3) < q*q*(q*q)
  convert Nat.mul_lt_mul_of_pos_right hl (pow_pos hq 3) using 1 <;> ring

/-- Divide a rich line by its intercept factor. A forbidden v rules out
only one y-coordinate, hence at most one point on the line. -/
theorem curve (ha : a ≠ 0) (hh : h ≠ 0) (hd : 0 < D) (he : 0 < E)
    (U : Finset F) (hR : 4*(2*(D*E))^4*(U.card+1) < Fintype.card F) :
    ∃ u v : F, u ≠ 0 ∧ v ≠ 0 ∧ v ∉ U ∧ v^E*(a*u^D+h) = 1 := by
  obtain ⟨⟨c,d⟩,hw,hc⟩ := rich_cosets ha hh (Nat.mul_pos hd he) _ hR
  obtain ⟨h1,h2⟩ := mem_product.mp hw
  obtain ⟨s,hs,hs'⟩ := member.mp h1
  obtain ⟨t,ht,ht'⟩ := member.mp h2
  dsimp at hs' ht' hc
  subst c d
  let V := U.image (fun v => t^(D*E)/v^E)
  let S := (coset (1:F) (D*E) ×ˢ coset 1 (D*E)).filter
    (onLine (a*s^(D*E),h*t^(D*E)))
  have hinj : Set.InjOn (fun x : F × F => x.2) ↑S := by
    intro x hx y hy heq
    have h1' := (mem_filter.mp hx).2
    have h2' := (mem_filter.mp hy).2
    change x.2 = y.2 at heq
    rw [onLine] at h1' h2'
    exact Prod.ext (mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero _ hs))
      (add_right_cancel (h1'.symm.trans (heq.trans h2')))) heq
  obtain ⟨⟨x,y⟩,hxy,hy⟩ : ∃ z ∈ S, z.2 ∉ V := by
    by_contra! h
    exact hc.not_ge ((card_le_card_of_injOn (s:=S) (t:=V) (fun z => z.2) (fun _ hz => h _ hz) hinj).trans
      card_image_le)
  obtain ⟨hxy,hline⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy'⟩ := mem_product.mp hxy
  obtain ⟨i,hi,hix⟩ := member.mp hx
  obtain ⟨j,hj,hjy⟩ := member.mp hy'
  simp only [onLine,one_mul] at hix hjy hline hy
  subst x y
  refine ⟨(s*i/t)^E,(t/j)^D,by positivity,by positivity,?_,?_⟩
  · intro hv
    apply hy
    exact mem_image.mpr ⟨_,hv,by rw [← pow_mul,div_pow];field_simp⟩
  rw [← pow_mul,← pow_mul,mul_comm E D,div_pow,div_pow,mul_pow]
  field_simp
  linear_combination -hline

end PowerClasses.Lines
