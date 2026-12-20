module

public import ReciprocalMass.Period

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real
open scoped Classical

structure Table where
  m : ℕ → ℕ
  hits : ℕ → Finset ℕ

namespace Table

variable (D : Table) (S : Finset ℕ)

def period := ∏ p ∈ S, D.m p

def read (p n n' : ℕ) := n ≡ n' [MOD D.m p] ∨
  (n % D.m p ∉ D.hits p ∧ n' % D.m p ∉ D.hits p)

def observes (f : Weight) := ∀ n n', (∀ p ∈ S, D.read p n n') → f n = f n'

def legal (L : ℕ) (y : ℝ) : Prop :=
  D.period S ∣ L ∧ (↑S : Set ℕ).Pairwise (fun p q => (D.m p).Coprime (D.m q)) ∧
    ∀ p ∈ S, 0 < D.m p ∧ (D.m p:ℝ) ≤ y ∧ 0 ∉ D.hits p ∧ D.hits p ⊆ range (D.m p)

variable {D S} {p L : ℕ} {f : Weight} {y : ℝ}

theorem observes.periodic (h : D.observes S f) : Period (D.period S) f := by
  intro n n' hn
  exact h n n' fun p hp => Or.inl (hn.of_dvd (dvd_prod_of_mem D.m hp))

theorem legal.restrict (h : D.legal (insert p S) L y) : D.legal S L y := by
  refine ⟨(prod_dvd_prod_of_subset _ _ D.m (subset_insert p S)).trans h.1, ?_,
    fun q hq => h.2.2 q (mem_insert_of_mem hq)⟩
  exact h.2.1.mono (show (↑S : Set ℕ) ⊆ ↑(insert p S) from fun _ hq => mem_insert_of_mem hq)

theorem legal.coprime (h : D.legal (insert p S) L y) (hp : p ∉ S) :
    (D.m p).Coprime (D.period S) := by
  apply Nat.coprime_prod_right_iff.mpr
  exact fun q hq => h.2.1 (mem_insert_self ..) (mem_insert_of_mem hq)
    (fun he => hp (he.symm ▸ hq))

def fixedAt (hc : (D.m p).Coprime (D.period S)) (r : ℕ) (f : Weight) : Weight :=
  fun n => f (Nat.chineseRemainder hc r n).val

theorem fixedAt_unit {hc : (D.m p).Coprime (D.period S)} (h : Unit f) (r : ℕ) :
    Unit (fixedAt hc r f) := fun _ => h _

theorem fixedAt_observes (h : D.observes (insert p S) f)
    {hc : (D.m p).Coprime (D.period S)} (r : ℕ) :
    D.observes S (fixedAt hc r f) := by
  intro n n' h'
  apply h
  intro q hq
  obtain ⟨a,b⟩ := (Nat.chineseRemainder hc r n).property
  obtain ⟨a',b'⟩ := (Nat.chineseRemainder hc r n').property
  rcases mem_insert.mp hq with he|hs
  · subst q; exact Or.inl (a.trans a'.symm)
  have hq' := dvd_prod_of_mem D.m hs
  have h₁ := b.of_dvd hq'
  have h₂ := b'.of_dvd hq'
  unfold read Nat.ModEq
  rw [show _ % D.m q = n % D.m q from h₁,show _ % D.m q = n' % D.m q from h₂]
  exact h' q hs

theorem decompose (h : D.observes (insert p S) f) (hl : D.legal (insert p S) L y)
    (hc : (D.m p).Coprime (D.period S)) (n : ℕ) :
    f n = fixedAt hc 0 f n + ∑ r ∈ D.hits p,
      (mask (D.m p) r (fixedAt hc r f) n - mask (D.m p) r (fixedAt hc 0 f) n) := by
  obtain ⟨hm,_,hz,hb⟩ := hl.2.2 p (mem_insert_self ..)
  have hx (r : ℕ) (hr : D.read p n r) : f n = fixedAt hc r f n := by
    apply h
    intro q hq
    obtain ⟨a,b⟩ := (Nat.chineseRemainder hc r n).property
    rcases mem_insert.mp hq with he|hs
    · subst q
      unfold read Nat.ModEq
      rw [show _ % D.m p = r % D.m p from a]
      exact hr
    exact Or.inl (b.of_dvd (dvd_prod_of_mem D.m hs)).symm
  have hv (r : ℕ) (hr : r ∈ D.hits p) (hne : r ≠ n%D.m p) :
      mask (D.m p) r (fixedAt hc r f) n - mask (D.m p) r (fixedAt hc 0 f) n = 0 := by
    have hn : ¬ n ≡ r [MOD D.m p] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (hb hr))]
      exact Ne.symm hne
    rw [mask,mask,mark_no hn,zero_mul,zero_mul,sub_zero]
  by_cases hh : n%D.m p ∈ D.hits p
  · rw [sum_eq_single_of_mem _ hh hv]
    have hn : n ≡ n%D.m p [MOD D.m p] := by simp [Nat.ModEq]
    rw [mask,mask,mark_yes hn,one_mul,one_mul,add_sub_cancel,(hx _ (Or.inl hn))]
  rw [sum_eq_zero (fun r hr => hv _ hr (by rintro rfl; contradiction)),add_zero]
  exact hx _ (Or.inr ⟨hh,by simpa using hz⟩)

end Table
end ReciprocalMass.Sieve
