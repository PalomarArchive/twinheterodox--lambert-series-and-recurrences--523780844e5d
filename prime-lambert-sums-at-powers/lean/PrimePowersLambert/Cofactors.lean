module

public import PrimePowersLambert.Independence
public import PrimePowersLambert.CycloDefinitions

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset Polynomial

theorem factorization (d m : ℕ) (hd : 0 < d) (hm : m ∣ d) :
    cofactor d m * cyclotomic m ℤ = X^d - 1 := by
  rw [cofactor,prod_erase_mul _ _ (Nat.mem_divisors.mpr ⟨hm,hd.ne'⟩),
    prod_cyclotomic_eq_X_pow_sub_one hd]

theorem cofactor_small (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (hv : m ∣ d) :
    (cofactor d m).natDegree < d := by
  have h : cofactor d m ≠ 0 := prod_ne_zero_iff.mpr fun j _ => cyclotomic_ne_zero j ℤ
  have he := congrArg natDegree (factorization d m hd hv)
  have hx : (X^d - 1 : ℤ[X]).natDegree = d := by simpa using (natDegree_X_pow_sub_C (n:=d) (1:ℤ))
  rw [natDegree_mul h (cyclotomic_ne_zero m ℤ),natDegree_cyclotomic,hx] at he
  have := Nat.totient_pos.mpr hm
  omega

theorem cofactor_real (d m b p : ℕ) (hd : 0 < d) (hm : m ∣ d) (hb : 2 ≤ b)
    (hp : 0 < p) (z : ℤ) :
    (z:ℝ) / (cyclotomic m ℝ).eval ((b:ℝ)^p) =
      (∑ i ∈ range d, (z:ℝ) * ((cofactor d m).coeff i:ℝ) * ((b:ℝ)^p)^i) /
      ((b:ℝ)^(d*p)-1) := by
  let x := (b:ℝ)^p
  have he := congrArg (eval₂ (Int.castRingHom ℝ) x) (factorization d m hd hm)
  rw [eval₂_mul,← eval_map (p := cyclotomic m ℤ),map_cyclotomic_int,eval₂_sub,eval₂_pow,
    eval₂_X,eval₂_one] at he
  unfold x at he
  rw [← pow_mul,mul_comm p d] at he
  have hv : (b:ℝ)^(d*p)-1 ≠ 0 := by linarith [SparseLambert.power b _ hb (Nat.mul_pos hd hp)]
  have hne : (cyclotomic m ℝ).eval ((b:ℝ)^p) ≠ 0 := by
    intro h;rw [h,mul_zero] at he;exact hv he.symm
  have hm' : 0 < m := Nat.pos_of_dvd_of_pos hm hd
  rw [eval₂_eq_sum_range' _ (cofactor_small d m hd hm' hm)] at he
  simp only [Int.coe_castRingHom] at he
  simp only [mul_assoc,← mul_sum]
  apply (div_eq_div_iff hne hv).mpr
  rw [mul_assoc,he]

theorem cofactor_independent (d : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (hd : 0 < d)
    (hI : ∀ m ∈ I, 0 < m) (hv : ∀ m ∈ I, m ∣ d)
    (hz : ∀ i < d, ∑ m ∈ I, z m * (cofactor d m).coeff i = 0) :
    ∀ m ∈ I, z m = 0 := by
  intro m hm
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp _ (hI m hm).ne'
  let E := eval₂RingHom (Int.castRingHom ℂ) ζ
  have hE : ∀ j, 0 < j → (E (cyclotomic j ℤ) = 0 ↔ j = m) := by
    intro j hj
    change eval₂ (Int.castRingHom ℂ) ζ (cyclotomic j ℤ) = 0 ↔ _
    rw [← eval_map,map_cyclotomic_int]
    change IsRoot (cyclotomic j ℂ) ζ ↔ _
    rw [isRoot_cyclotomic_iff_charZero hj]
    exact ⟨fun h => h.unique hζ,fun h => h.symm ▸ hζ⟩
  have hn : E (cofactor d m) ≠ 0 := by
    rw [cofactor,map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact mt (hE j (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hj').1 hd)).mp hne
  have ha : ∑ j ∈ I, (z j:ℂ) * E (cofactor d j) = 0 := by
    have he : ∀ j ∈ I, (z j:ℂ) * E (cofactor d j) =
        ∑ i ∈ range d, ((z j * (cofactor d j).coeff i : ℤ):ℂ) * ζ^i := by
      intro j hj
      change _ * eval₂ (Int.castRingHom ℂ) ζ _ = _
      rw [eval₂_eq_sum_range' _ (cofactor_small d j hd (hI j hj) (hv j hj)),mul_sum]
      simp only [Int.coe_castRingHom,Int.cast_mul,mul_assoc]
    rw [sum_congr rfl he,sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [← sum_mul,← Int.cast_sum,hz i (mem_range.mp hi),Int.cast_zero,zero_mul]
  rw [sum_eq_single_of_mem m hm] at ha
  · exact_mod_cast (mul_eq_zero.mp ha).resolve_right hn
  intro j _ hne
  rw [cofactor,map_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne,
    Nat.mem_divisors.mpr ⟨hv m hm,hd.ne'⟩⟩) ((hE m (hI m hm)).mpr rfl),mul_zero]

end PrimePowersLambert
