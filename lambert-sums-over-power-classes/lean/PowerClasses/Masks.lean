module

public import PowerClasses.Track

@[expose] public section
noncomputable section
namespace PowerClasses.Layers
open Finset Polynomial
open scoped Classical

def difference (r : ℕ) (a : ℕ → ℤ) (n : ℕ) := a n - dil (2^r) a n

def mask (A : ℕ → Bool) (r : ℕ) := ∑ i ∈ range r, C (layer (digit A) i)*X^i

def O (A : ℕ → Bool) := layer (digit A) 0

def D (t : Finset ℕ) (d : ℕ → ℤ) : R := ∑ j ∈ t, mass j (d j)

variable {a : ℕ → ℤ} {i j r n : ℕ} {A : ℕ → Bool} {P : R[X]}
  {s t : Finset ℕ} {c d : ℕ → ℤ}

theorem mask_coeff (A : ℕ → Bool) (r i : ℕ) :
    (mask A r).coeff i = if i < r then layer (digit A) i else 0 := by
  simp [mask]

theorem Tracks.diff (h : Tracks a P) (r : ℕ) : Tracks (difference r a) ((1-X^r)*P) := by
  rw [sub_mul,one_mul]
  exact h.sub (h.shift r)

theorem mask_track (ha : Classes A r) : Tracks (difference r (digit A)) (mask A r) := by
  intro i
  unfold difference
  rw [mask_coeff,sub_layer]
  split
  next hi => rw [layer_short _ hi,sub_zero]
  next hi =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [hk,add_comm r,layer_shift]
    symm
    apply sub_eq_zero.mpr
    ext n
    by_cases hn : Odd n
    · have hp : 0 < n := Nat.pos_of_ne_zero (by rintro rfl;simp at hn)
      rw [at_odd hn,at_odd hn,add_comm k,pow_add,mul_assoc]
      simp [digit,ha.2 2 (2^k*n) (by decide) (by positivity),hp.ne']
    rw [at_even hn,at_even hn]

theorem odds_track (A : ℕ → Bool) : Tracks (odds A) (C (O A)) := by
  intro i
  cases i with
  | zero =>
    rw [coeff_C_zero]; ext n
    by_cases hn : Odd n <;> simp [layer_apply,O,odds,hn]
  | succ k =>
    rw [coeff_C_of_ne_zero (by omega)]
    ext n
    have he : Even (2^(k+1)*n) :=
      even_iff_two_dvd.mpr ((dvd_pow_self 2 (by omega : k+1 ≠ 0)).trans (dvd_mul_right ..))
    simp [layer_apply,odds,Nat.not_odd_iff_even.mpr he]

theorem Tracks.twice (h : Tracks a P) : Tracks (fun n => 2*a n) (2*P) := by
  simpa only [two_mul] using h.add h

theorem Tracks.negative (h : Tracks a P) : Tracks (fun n => -a n) (-P) := by
  simpa only [zero_sub] using tracks_zero.sub h

theorem signed_mask (ha : Classes A r) :
    Tracks (difference r (reflect A)) (mask A r - 2*(1-X)*(1-X^r)*C (O A)) := by
  have he := ((odds_track A).twice.negative.add (((odds_track A).shift 1).twice)).diff r
  have ht := (mask_track ha).add he
  convert ht.congr (g:=difference r (reflect A)) (by
    intro n _
    simp only [difference,reflect,dil,pow_one]
    split_ifs <;> ring) using 1
  ring

theorem D_mul (ht : ∀ j ∈ t, Odd j) (d : ℕ → ℤ) (a : ℕ → ℤ) (i : ℕ) :
    layer (mix t d a) i = D t d * layer a i := by
  induction t using Finset.induction_on with
  | empty => simp [D,show mix ∅ d a = (fun _ => 0) by ext;simp [mix],← tracks_zero i]
  | @insert j t hj ih =>
    rw [show mix (insert j t) d a = fun n => d j*dil j a n + mix t d a n from by
      ext;simp [mix,sum_insert hj],add_layer,odd_dilate (ht j (mem_insert_self ..)),
      ih (fun k hk => ht k (mem_insert_of_mem hk))]
    rw [D,D,sum_insert hj,add_mul]

theorem D_ne (ht : ∀ j ∈ t, Odd j) (hd : ¬∀ i ∈ t, d i = 0) : D t d ≠ 0 := by
  push Not at hd
  obtain ⟨j,hj,h⟩ := hd
  intro he
  have hv : (D t d) j = ∑ i ∈ t, mass i (d i) j := by
    unfold D
    clear ht hj he
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [sum_insert hi,add_apply,sum_insert hi]
      exact congrArg (_ + ·) ih
  rw [he,sum_eq_single_of_mem j hj (fun i _ hi => by simp [on_mass,hi.symm]),
    on_mass,ite_eq_left (And.intro rfl (ht j hj))] at hv
  exact h (by exact_mod_cast (show (0:ℂ) = d j from hv).symm)

end PowerClasses.Layers
