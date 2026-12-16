module

public import SignedPairs.Stars
public import PrimeWords.Applications

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset


open PrimeWords

variable {c C b : ℕ} {f : ℕ → ℤ}

def primePart (f : ℕ → ℤ) (n : ℕ) := if n.Prime then f n else 0

theorem primePart_bound (hw : Bounded f C) : Bounded (primePart f) C := by
  intro n
  unfold primePart
  split
  · exact hw n
  simp

theorem primePart_finite (hb : 2 ≤ b) (hf : Supported f) (hw : Bounded f C)
    (hall : AllWhole b (contribution f)) : (Function.support (primePart f)).Finite := by
  apply (finite_rays hb hf hw hall Nat.one_pos (by simp)).subset
  intro p hp
  by_cases h : p.Prime
  · exact ⟨h,by simpa [Function.mem_support,ray,cross,primePart,h] using hp⟩
  simp [Function.mem_support,primePart,h] at hp

theorem after_primePart (hb : 2 ≤ b) (hf : Supported f) (hw : Bounded f C)
    (hall : AllWhole b (contribution f)) : Sparse (f - primePart f) 2 C := by
  have hpair (n) (hn : (f - primePart f) n ≠ 0) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q := by
    by_cases hp : n.Prime
    · simp [primePart,hp] at hn
    exact (hf n (by simpa [primePart,hp] using hn)).resolve_left hp
  refine ⟨?_,?_,?_,fun p hp => ?_⟩
  · intro n hn
    obtain ⟨p,q,hp,hq,rfl⟩ := hpair _ hn
    exact (pair_shape hp hq).1
  · intro n hn
    obtain ⟨p,q,hp,hq,rfl⟩ := hpair _ hn
    exact (pair_shape hp hq).2.le
  · intro n
    by_cases hp : n.Prime
    · simp [primePart,hp]
    simpa [primePart,hp] using hw n
  have h1 := primePart_finite hb hf hw hall
  have h2 := finite_rays hb hf hw hall hp.pos (by rw [hp.primeFactors];simp)
  apply ((h1.union h2).image (fun q => p*q)).subset
  intro e he
  obtain ⟨hd,hn⟩ := he
  have aux (q : ℕ) (hq : q.Prime) (he : e = p*q) : q ∈ Function.support (primePart f) ∪ Rays f p := by
    by_cases hs : f q = 0
    · right
      refine ⟨hq,?_⟩
      rw [he] at hn
      have hn' : f (p*q) ≠ 0 := by simpa [primePart,(pair_shape hp hq).1.2] using hn
      simpa [ray,cross,hp.primeFactors,hq.primeFactors,hs,mul_comm] using hn'
    left
    simpa [Function.mem_support,primePart,hq] using hs
  obtain ⟨s,t,hs,ht,he⟩ := hpair e hn
  rw [he] at hd
  rcases hp.dvd_mul.mp hd with hx|hx
  · have hst := he.trans (congrArg (· * t) ((Nat.prime_dvd_prime_iff_eq hp hs).mp hx).symm)
    exact ⟨t,aux t ht hst,hst.symm⟩
  have hts := he.trans ((mul_comm s t).trans
    (congrArg (· * s) ((Nat.prime_dvd_prime_iff_eq hp ht).mp hx).symm))
  exact ⟨s,aux s hs hts,hts.symm⟩

theorem integral_finite (hb : 2 ≤ b) (hf : Supported f) (hw : Bounded f C)
    (z : ℤ) (hz : lambert b f = z) : (Function.support f).Finite := by
  have he := (expansion hb hw).2
  rw [hz] at he
  have hall := Whole.tails (a:=contribution f) ⟨z,he⟩ hb
  have hp := primePart_finite hb hf hw hall
  obtain ⟨q,hq⟩ := lambert_finite b hp
  have hv : (Function.support (f - primePart f)).Finite := by
    apply (signed_criterion hb (after_primePart hb hf hw hall)).mp
    refine ⟨z-q,?_⟩
    rw [Rat.cast_sub,Rat.cast_intCast,← hz,← hq]
    unfold lambert
    rw [← (expansion hb hw).1.tsum_sub (expansion hb (primePart_bound hw)).1]
    simp only [Pi.sub_apply,Int.cast_sub,sub_div]
  apply (hp.union hv).subset
  intro n hn
  by_cases ht : primePart f n = 0
  · exact Or.inr (by simpa [Function.mem_support,ht] using hn)
  exact Or.inl ht

/-- Theorem 1. No restrictions on signs, repetitions or local finiteness. -/
theorem signed_pairs (hb : 2 ≤ b) : criterion b := by
  rintro f hf ⟨C,hC⟩
  have hw : Bounded f C := fun n => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hC n
  refine ⟨(expansion hb hw).1,?_,?_⟩
  · rintro ⟨q,hq⟩
    obtain ⟨D,z,hd,he⟩ := denominators ({0} : Finset ℕ) (fun _ => q)
    have hm : Supported (multiple D f) := fun n hn =>
      hf n (fun h => hn (by simp [multiple,h]))
    have hc : Bounded (multiple D f) (D.natAbs*C) := by
      intro n
      rw [multiple,abs_mul,Nat.cast_mul,Int.natCast_natAbs]
      exact mul_le_mul_of_nonneg_left (hw n) (abs_nonneg _)
    have hz : lambert b (multiple D f) = z 0 := by
      rw [lambert_mul,he 0 (mem_singleton_self _),hq]
      rfl
    exact (integral_finite hb hm hc (z 0) hz).subset fun n hn => mul_ne_zero hd hn
  intro h
  obtain ⟨r,hr⟩ := lambert_finite b h
  exact ⟨r,hr.symm⟩

end SignedPairs
