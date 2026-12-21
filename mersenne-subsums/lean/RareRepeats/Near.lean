module

public import RareRepeats.Late

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
variable {s : Finset ℕ} {N r K : ℕ}

/-- K is the inverse spacing in units of N. -/
def Spaced (N K : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → N ≤ K*(j-i)

theorem Spaced.mono {t : Finset ℕ} (h : Spaced N K s) (ht : t ⊆ s) : Spaced N K t :=
  fun i hi j hj => h i (ht hi) j (ht hj)

theorem Spaced.near (h : Spaced N K s) (hn : 0 < N) (hr : 0 < r) (a : ℕ)
    (ha : ∀ i ∈ s, a ≤ i ∧ ¬ Far N r a i) : s.card ≤ K/r^2 + 1 := by
  let v (i : ℕ) := K*(i-a)/N
  have hl (i) (hi : i ∈ s) : v i ∈ range (K/r^2+1) := by
    rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity : 0 < r^2)]
    have hh : r^2*(i-a) ≤ N := (lt_of_not_ge (ha i hi).2).le
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = v i*N * r^2 := by ring
      _ ≤ K*(i-a)*r^2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = K*(r^2*(i-a)) := by ring
      _ ≤ K*N := Nat.mul_le_mul_left _ hh
  have hu (i) (hi : i ∈ s) (j) (hj : j ∈ s) (ij : i < j) : v i < v j := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    rw [Nat.succ_mul]
    have eq : i-a+(j-i) = j-a := by have := (ha i hi).1;omega
    rw [← eq,mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (h i hi j hj ij)
  have inj : Set.InjOn v s := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim ((hu i hi j hj a).ne eq)
    · exact a
    exact False.elim ((hu j hj i hi a).ne eq.symm)
  simpa using card_le_card_of_injOn v hl inj

theorem Spaced.two (h : Spaced N K s) (hn : 0 < N) (hr : 0 < r)
    (ht : ∀ i ∈ s, ∀ j ∈ s, ∀ l ∈ s, Far N r i j → Far N r j l → False) :
    s.card ≤ 2*(K/r^2+1) := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simp [he]
  let i := s.min' hs
  let u := s.filter (fun j => ¬Far N r i j)
  let v := s.filter (Far N r i)
  have hi : i ∈ s := min'_mem _ _
  have h1 : u.card ≤ K/r^2+1 := by
    apply (h.mono (filter_subset _ _)).near hn hr i
    intro j hj
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    exact ⟨min'_le _ j hj,hf⟩
  have h2 : v.card ≤ K/r^2+1 := by
    rcases v.eq_empty_or_nonempty with he|hv
    · simp [he]
    let j := v.min' hv
    obtain ⟨hj,hf⟩ := mem_filter.mp (show j ∈ v from min'_mem _ _)
    apply (h.mono (filter_subset _ _)).near hn hr j
    intro l hl
    exact ⟨min'_le _ l hl,ht i hi j hj l (mem_filter.mp hl).1 hf⟩
  have eq : v.card + u.card = s.card := card_filter_add_card_filter_not ..
  omega

end Trial
end RareRepeats
