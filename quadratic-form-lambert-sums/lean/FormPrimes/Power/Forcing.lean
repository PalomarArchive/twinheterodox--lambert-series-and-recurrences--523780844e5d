module

public import FormPrimes.Power.Interpolate

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

def Exact (n p k : ℕ) := p^(k-1) ∣ n ∧ ¬p^k ∣ n

variable {f g : ℕ → ℤ} {P S : Finset ℕ} {r L n u v p k b j s U : ℕ}

theorem Orbit.strip (h : Orbit g P r L) (hp : p ∈ P) (hn : 0 < n)
    (hk : 0 < k) (he : Exact n p (r*k)) (hl : n ≤ L) :
    ∃ w : ℕ, 0 < w ∧ w ≤ n ∧ n = (p^r)^(k-1)*w ∧
      contribution g n = (k:ℤ)*contribution g w := by
  have hr := h.period
  have hh := (h.prime p hp).pos
  have hv : r*k-1 = r*(k-1)+(r-1) := by
    have := Nat.le_mul_of_pos_right r hk
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  obtain ⟨y,hy⟩ := he.1
  rw [hv,pow_add,pow_mul,mul_assoc] at hy
  let w := p^(r-1)*y
  change n = (p^r)^(k-1)*w at hy
  have hw : 0 < w := Nat.pos_of_mul_pos_left (hy ▸ hn : 0 < (p^r)^(k-1)*w)
  have hu := pow_pos hh r
  refine ⟨w,hw,by rw [hy]; exact Nat.le_mul_of_pos_left _ (pow_pos hu _),hy,?_⟩
  have hc : ¬p^r ∣ w := by
    intro hd
    apply he.2
    rw [hy,pow_mul,show k = k-1+1 by omega,pow_succ,Nat.add_sub_cancel]
    exact Nat.mul_dvd_mul_left _ hd
  by_cases hm : k = 1
  · simpa [hm] using congrArg (contribution g) hy
  have h1 : (p^r)^(k-1)*w ≤ L := hy.symm ▸ hl
  have h2 : p^r*w ≤ L := (Nat.mul_le_mul_right _
    (le_self_pow₀ hu (by omega : k-1 ≠ 0))).trans h1
  have eq : step (p^r) (contribution g) w = contribution g w := by
    rw [step,h.split hp hw h2,truncated (h.prime p hp) hr hw hu
      (show p^(r-1) ∣ w by exact dvd_mul_right ..) (dvd_refl _),outside]
    have hf : (w.divisors.filter fun d => ¬ p^r ∣ d) = w.divisors :=
      filter_eq_self.mpr (fun d hd hd' => hc (hd'.trans (Nat.mem_divisors.mp hd).1))
    rw [hf]
    rfl
  have hx := h.flat.repeated hp hh hw h1
  rw [eq,step,← hy,Nat.cast_sub hk,Nat.cast_one] at hx
  linear_combination hx

theorem Exact.cancel (h : Exact n p k) (he : n = u*v) (hc : p.Coprime u) :
    Exact v p k := by
  rw [he] at h
  exact ⟨(hc.pow_left _).dvd_of_dvd_mul_left h.1,
    fun hd => h.2 (hd.trans (dvd_mul_left ..))⟩

theorem Orbit.forced (h : Orbit g P r L) (hk : 0 < k)
    (hs : S ⊆ P) (hn : 0 < n) (hl : n ≤ L) (he : ∀ p ∈ S, Exact n p (r*k)) :
    (k:ℤ)^S.card ∣ contribution g n := by
  induction S using Finset.induction_on generalizing n with
  | empty => simp
  | @insert p S hp ih =>
    have hp' := hs (mem_insert_self p S)
    obtain ⟨w,hw,h1,h2,h3⟩ := h.strip hp' hn hk (he p (mem_insert_self p S)) hl
    rw [card_insert_of_notMem hp,pow_succ',h3]
    have hs' : S ⊆ P := (subset_insert ..).trans hs
    refine mul_dvd_mul_left _ (ih hs' hw (h1.trans hl) ?_)
    intro q hq
    have hc : q.Coprime p := (h.prime q (hs' hq)).coprime_iff_not_dvd.mpr
      (fun hd => hp (((Nat.prime_dvd_prime_iff_eq (h.prime _ (hs' hq))
        (h.prime _ hp')).mp hd) ▸ hq))
    exact (he q (mem_insert_of_mem hq)).cancel h2 ((hc.pow_right _).pow_right _)

theorem Orbit.center (h : Orbit g P r L) (hu : PrimeProduct P u)
    (hn : 0 < n) (hl : u^(r*k)*n ≤ L) :
    (k:ℤ) ∣ contribution g (u^(r*k)*n) - contribution g n := by
  simpa only [one_mul,step] using
    (h.flat.multiple hu h.prime (q:=1) (fun _ _ _ => one_dvd _) hn hl)

end PowerClasses
