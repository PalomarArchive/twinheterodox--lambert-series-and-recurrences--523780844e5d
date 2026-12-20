module

public import ReciprocalMass.Roots

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real
open scoped Classical

abbrev Rules := Finset (ℕ × ℕ)

def Avoid (E : Rules) (n : ℕ) := ∀ e ∈ E, ¬ e.2 ∣ n+e.1
def avoid (E : Rules) : Weight := fun n => mark (Avoid E n)
def keep (E : Rules) (S : Finset ℕ) := E.filter fun e => e.2.primeFactors ⊆ S

def Fits (J Y : ℕ) (E : Rules) (S : Finset ℕ) := ∀ e ∈ E,
  e.1 ∈ Icc 1 J ∧ 0 < e.2 ∧ e.2 ≤ Y ∧ e.2.primeFactors ⊆ S

variable {J Y p n n' j v L : ℕ} {E F : Rules} {S U : Finset ℕ}

theorem avoid_unit (E : Rules) : Unit (avoid E) := by
  intro n
  refine ⟨mark_nn _,?_⟩
  simp only [avoid,mark]
  split <;> norm_num

theorem avoid_mono (h : F ⊆ E) (n : ℕ) : avoid E n ≤ avoid F n :=
  mark_le fun hn e he => hn e (h he)

theorem keep_subset (E : Rules) (S : Finset ℕ) : keep E S ⊆ E := filter_subset ..

theorem Fits.full (h : Fits J Y E S) : keep E S = E :=
  filter_true_of_mem fun e he => (h e he).2.2.2

theorem Fits.subset (h : Fits J Y E S) (h' : F ⊆ E) : Fits J Y F S :=
  fun e he => h e (h' he)

theorem Fits.keep (h : Fits J Y E S) (U : Finset ℕ) :
    Fits J Y (Sieve.keep E U) U := by
  intro e he
  obtain ⟨he',hs⟩ := mem_filter.mp he
  obtain ⟨hj,hv,hy,_⟩ := h _ he'
  exact ⟨hj,hv,hy,hs⟩

theorem read_symm {D : Table} (hr : D.read p n n') : D.read p n' n :=
  hr.elim (fun he => Or.inl he.symm) (fun hh => Or.inr hh.symm)

theorem read_hit (hp : p.Prime) (hy : p ≤ Y) (hj : j ∈ Icc 1 J)
    (hd : p ∣ n+j) (hr : (roots J Y).read p n n') :
    n ≡ n' [MOD modulus Y p] := by
  apply hr.resolve_right
  intro hh
  have he : n ≡ n % modulus Y p [MOD modulus Y p] := by simp [Nat.ModEq]
  exact hh.1 (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (modulus_pos Y hp)),
    j,hj,((he.add_right j).dvd_iff (dvd_modulus hp hy)).mp hd⟩)

theorem read_dvd (hj : j ∈ Icc 1 J) (hv : 0 < v) (hy : v ≤ Y) (hs : v.primeFactors ⊆ S)
    (hr : ∀ p ∈ S, (roots J Y).read p n n') (hd : v ∣ n+j) : v ∣ n'+j := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  by_cases hz : k = 0
  · simp [hz]
  have hd' := (dvd_pow_self p hz).trans hk
  have he := read_hit hp ((Nat.le_of_dvd hv hd').trans hy) hj (hd'.trans hd)
    (hr _ (hs (Nat.mem_primeFactors.mpr ⟨hp,hd',hv.ne'⟩)))
  have hm : p^k ∣ modulus Y p :=
    pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hv hk).trans hy))
  exact ((he.add_right j).dvd_iff hm).mp (hk.trans hd)

theorem Fits.observes (h : Fits J Y E S) : (roots J Y).observes S (avoid E) := by
  intro n n' hr
  apply congrArg mark
  apply propext
  constructor
  · intro ha e he hd
    obtain ⟨hj,hv,hy,hs⟩ := h e he
    exact ha e he (read_dvd hj hv hy hs (fun p hp => read_symm (hr _ hp)) hd)
  intro ha e he hd
  obtain ⟨hj,hv,hy,hs⟩ := h e he
  exact ha e he (read_dvd hj hv hy hs hr hd)

theorem keep_loss (h : Fits J Y E S) (U : Finset ℕ) (p n : ℕ) :
    avoid (keep E U) n - mark (Hit J p n)*avoid (keep E U) n ≤
      avoid (keep E (insert p U)) n := by
  by_cases hh : Hit J p n
  · rw [mark_yes hh,one_mul,sub_self]
    exact mark_nn _
  rw [mark_no hh,zero_mul,sub_zero]
  apply mark_le
  intro ha e he hd
  obtain ⟨he',hs⟩ := mem_filter.mp he
  refine ha e (mem_filter.mpr ⟨he',?_⟩) hd
  intro q hq
  rcases mem_insert.mp (hs hq) with heq|hu
  · subst q
    exact (hh ⟨e.1,(h e he').1,(Nat.mem_primeFactors.mp hq).2.1.trans hd⟩).elim
  exact hu

end ReciprocalMass.Sieve
