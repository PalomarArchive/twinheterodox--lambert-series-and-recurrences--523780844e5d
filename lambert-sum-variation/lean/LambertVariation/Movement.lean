module

public import LambertVariation.Threat

@[expose] public section
noncomputable section
namespace LambertVariation.Walk
open Finset Real Sieve
open scoped Classical

variable {s g d v A B r w h n u x q L : ℕ} {X : ℝ} {E : Finset ℕ} {f : ℕ → ℤ}

def effect (f : ℕ → ℤ) (q n : ℕ) : ℤ :=
  if q=1 then f n else f (q*n)-f n

structure Changes (f : ℕ → ℤ) (q h : ℕ) (X : ℝ) (E : Finset ℕ) : Prop where
  basic : q = 1 ∨ q.Prime
  step : 0 < h
  covers : ∀ n, 0 < n → (↑(q*(n+h)):ℝ) ≤ X → effect f q (n+h) ≠ effect f q n → n ∈ E

theorem Changes.walk (t : Changes f q h X E) (ha : 0 < A) (he : A ≡ B [MOD h])
    (hle : A ≤ B) (hb : (↑(q*B):ℝ) ≤ X) (hn : ∀ d ∈ E, A ≤ d → d < B → False) :
    effect f q A = effect f q B := by
  obtain ⟨l,hl⟩ := (Nat.modEq_iff_dvd' hle).mp he
  have hh : B = A+h*l := by omega
  subst B
  clear he hle hl
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ,← add_assoc] at hb hn ⊢
    have hp := t.step
    refine (ih ((Nat.cast_le.mpr (Nat.mul_le_mul_left q (Nat.le_add_right ..))).trans hb)
      (fun d hd hd' hd'' => hn d hd hd' (by omega))).trans ?_
    exact (of_not_not fun h' => hn _ (t.covers (A+h*l) (by omega) hb h')
      (by omega) (by omega)).symm

theorem Changes.compare (t : Changes f q h X E) (ha : 0 < A) (hb : 0 < B)
    (he : A ≡ B [MOD h]) (hu : u ∈ g.divisors)
    (hv : v ∈ ((n+s)/g).divisors) (hv' : 1 < v)
    (hs : (↑(q*(n+s)):ℝ) ≤ X) (h₁ : u*A ∣ g) (h₂ : u*B ∣ g)
    (hn : ¬hits s g A B E n) (hn' : ¬hits s g B A E n) :
    effect f q (u*A*v) = effect f q (u*B*v) := by
  have hg := Nat.pos_of_mem_divisors hu
  have hw : g*v ≤ n+s := by
    refine (Nat.mul_le_mul_left g (Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Nat.mem_divisors.mp hv).2) (Nat.mem_divisors.mp hv).1)).trans (Nat.mul_div_le ..)
  have hh := (he.mul_left u).mul_right v
  have ht (r) (hr : u*r ∣ g) : (↑(q*(u*r*v)):ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_left q ((Nat.mul_le_mul_right v (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2) hr)).trans hw))).trans hs
  rcases le_total (u*A*v) (u*B*v) with hle|hle
  · exact t.walk (by positivity) hh hle (ht _ h₂)
      fun d hd hd' hd'' => hn ⟨u,hu,d,hd,v,hv,hv',hd',hd''⟩
  exact (t.walk (by positivity) hh.symm hle (ht _ h₁)
    fun d hd hd' hd'' => hn' ⟨u,hu,d,hd,v,hv,hv',hd',hd''⟩).symm

theorem box (hq : q = 1 ∨ q.Prime) (hl : 0 < L)
    (ht : ∀ z ∈ (q^(L-1)).divisors, effect f q (A*z) = effect f q (B*z)) :
    (L:ℤ) ∣ ∑ z ∈ (q^(L-1)).divisors, (f (A*z)-f (B*z)) := by
  rcases hq with rfl|hq
  · simp [effect] at ht
    simp [ht]
  have he (i : ℕ) (hi : i < L) : f (A*q^i)-f (B*q^i) = f A-f B := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := ht (q^i) (Nat.mem_divisors.mpr ⟨pow_dvd_pow q (by omega),
        (pow_pos hq.pos _).ne'⟩)
      simp only [effect,ite_eq_right hq.ne_one] at hh
      rw [pow_succ,← mul_assoc,← mul_assoc,mul_comm _ q,mul_comm (B*_) q]
      linarith [ih (by omega)]
  rw [Nat.sum_divisors_prime_pow hq,Nat.sub_add_cancel hl]
  rw [sum_congr rfl (fun i hi => he i (mem_range.mp hi)),sum_const,card_range,
    nsmul_eq_mul]
  exact dvd_mul_right ..

end LambertVariation.Walk
