module

public import LambertVariation.Error

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

/-- Linear combinations of bounded periodic tests, charged by sum of periods. -/
inductive Charge {I : Type} (L : ℕ) : Test I → ℝ → Prop
  | atom {K : ℕ} {f : Test I} (hK : 0 < K) (hd : K ∣ L)
      (hs : small f) (hf : repeats K f) : Charge L f K
  | sub {f g : Test I} {a b : ℝ} (hf : Charge L f a) (hg : Charge L g b) :
      Charge L (f-g) (a+b)
  | raise {f : Test I} {a b : ℝ} (hf : Charge L f a) (hab : a ≤ b) : Charge L f b

variable {I : Type} {R K L : ℕ} {f g : Test I} {a b : ℝ}

theorem Charge.one (L : ℕ) : Charge L (1 : Test I) 1 := by
  simpa using Charge.atom (K:=1) (f:=(1:Test I)) (by decide) (one_dvd L)
    (fun _ => ⟨zero_le_one,le_rfl⟩) (fun _ _ _ => rfl)

theorem Charge.nn (h : Charge L f a) : 0 ≤ a := by
  induction h with
  | atom => positivity
  | sub _ _ hi hj => exact add_nonneg hi hj
  | raise _ hab hi => exact hi.trans hab

theorem Charge.lift (h : Charge L f a) (hd : L ∣ K) : Charge K f a := by
  induction h with
  | atom hz hv hs hf => exact .atom hz (hv.trans hd) hs hf
  | sub _ _ hi hj => exact hi.sub hj
  | raise _ hab hi => exact hi.raise hab

theorem Charge.mix (h : Charge L f a) (hz : 0 < K) (hd : K ∣ L)
    (hs : small g) (hg : repeats K g) : Charge L (f*g) (a*K) := by
  induction h with
  | @atom D f hD hv ht hf =>
    refine (Charge.atom (f:=f*g) (Nat.lcm_pos hD hz) (Nat.lcm_dvd hv hd) ?_ ?_).raise ?_
    · exact fun x => ⟨mul_nonneg (ht x).1 (hs x).1,
        (mul_le_mul (ht x).2 (hs x).2 (hs x).1 zero_le_one).trans_eq (one_mul _)⟩
    · intro x y hxy
      simp only [Pi.mul_apply,hf x y (fun i => (hxy i).of_dvd (Nat.dvd_lcm_left ..)),
        hg x y (fun i => (hxy i).of_dvd (Nat.dvd_lcm_right ..))]
    · exact_mod_cast Nat.lcm_le_mul hD hz
  | sub _ _ hi hj => rw [sub_mul,add_mul];exact hi.sub hj
  | raise _ hab hi => exact hi.raise (mul_le_mul_of_nonneg_right hab (by positivity))

theorem Charge.mul (h : Charge L f a) (j : Charge L g b) : Charge L (f*g) (a*b) := by
  induction j with
  | atom hz hd hs hg => exact h.mix hz hd hs hg
  | sub _ _ hi hj => rw [mul_sub,mul_add];exact hi.sub hj
  | raise _ hab hi => exact hi.raise (mul_le_mul_of_nonneg_left hab h.nn)

theorem Charge.prod {J : Type} {s : Finset J} {u : J → Test I}
    (h : ∀ j ∈ s, Charge L (u j) a) : Charge L (∏ j ∈ s, u j) (a^s.card) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,pow_zero]; exact one L
  | @insert j s hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,pow_succ']
    exact (h j (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Charge.period (h : Charge L f a) : repeats L f := by
  induction h with
  | atom _ hd _ hf => exact fun x y h => hf x y fun i => (h i).of_dvd hd
  | sub _ _ hi hj =>
    intro x y h
    rw [Pi.sub_apply,Pi.sub_apply,hi x y h,hj x y h]
  | raise _ _ hi => exact hi

theorem Charge.error [Fintype I] (h : Charge L f a) (hL : 0 < L) (hR : 0 < R) :
    |mean R f - mean L f| * R ≤ 3^Fintype.card I*a := by
  induction h with
  | atom hk hd hs hf =>
    rw [repeat_mean hk hf hd hL]
    exact periodic_error hk hf hs hR
  | @sub f g _ _ _ _ hi hj =>
    have hh (M) : mean M (f-g) = mean M f - mean M g := by
      simp only [mean,Pi.sub_apply,expect_sub_distrib]
    rw [hh,hh,sub_sub_sub_comm,mul_add]
    refine (mul_le_mul_of_nonneg_right (abs_sub ..) (by positivity : (0:ℝ) ≤ R)).trans ?_
    rw [add_mul]
    exact add_le_add hi hj
  | raise _ hab hi => exact hi.trans (mul_le_mul_of_nonneg_left hab (by positivity))

end LambertVariation.Mesh
