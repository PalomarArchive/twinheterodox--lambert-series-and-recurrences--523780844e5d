module

public import FormPrimes.Power.Increment

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

def diff (s : ℕ) : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f => f
  | j+1, f => step s (diff s j f)

variable {f g : ℕ → ℤ} {P : Finset ℕ} {r L n u v p k b j s U : ℕ}

theorem Flat.cut (h : Flat f P r L) (hl : U ≤ L) : Flat f P r U :=
  fun p hp n hn h1 => h p hp n hn (h1.trans hl)

theorem Flat.change (h : Flat f P r L) (hs : 0 < s) (hl : s*U ≤ L) :
    Flat (step s f) P r U := by
  intro p hp n hn hu
  have he := h p hp n hn (hu.trans ((Nat.le_mul_of_pos_left _ hs).trans hl))
  have he' := h p hp (s*n) (Nat.mul_pos hs hn) (by
    rw [mul_left_comm _ s, mul_left_comm _ s]
    exact (Nat.mul_le_mul_left s hu).trans hl)
  simp only [step] at he he' ⊢
  rw [mul_left_comm s, mul_left_comm s (p^r)]
  omega

theorem Flat.diff (h : Flat f P r L) (hs : 0 < s) (hl : s^j*U ≤ L) :
    Flat (PowerClasses.diff s j f) P r U := by
  induction j generalizing U with
  | zero =>
    rw [pow_zero,one_mul] at hl
    exact h.cut hl
  | succ j ih =>
    rw [pow_succ,mul_assoc] at hl
    exact (ih hl).change hs le_rfl

theorem Orbit.differ (h : Orbit g P r L) (hv : PrimeProduct P v)
    (hn : 0 < n) (hl : (v^(r*b))^j*n ≤ L) :
    (b:ℤ)^j ∣ diff (v^(r*b)) j (contribution g) n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,mul_assoc] at hl
    rw [pow_succ,diff]
    exact (h.flat.diff (pow_pos hv.1 _) hl).multiple hv h.prime
      (fun x hx h1 => ih hx ((Nat.mul_le_mul_left _ h1).trans hl)) hn le_rfl

theorem diff_zero {q : ℤ} (f : ℕ → ℤ)
    (h : ∀ k ≤ j, q ∣ f (s^k*n)) : q ∣ diff s j f n := by
  induction j generalizing n with
  | zero => simpa [diff] using h 0 le_rfl
  | succ j ih =>
    rw [diff,step]
    exact dvd_sub (ih fun k hk => by rw [← mul_assoc,← pow_succ];exact h _ (Nat.succ_le_succ hk))
      (ih fun k hk => h k (by omega))

theorem diff_recover {q : ℤ} (f : ℕ → ℤ)
    (h : ∀ k, 0 < k → k ≤ j → q ∣ f (s^k*n))
    (hd : q ∣ diff s j f n) : q ∣ f n := by
  induction j with
  | zero => exact hd
  | succ j ih =>
    apply ih (fun k hk hh => h k hk (by omega))
    have hv : q ∣ diff s j f (s*n) := diff_zero f (fun k hk => by
      rw [← mul_assoc,← pow_succ]
      exact h _ (by omega) (Nat.succ_le_succ hk))
    rw [diff,step] at hd
    simpa using dvd_sub hv hd

theorem diff_sub (s j : ℕ) (f g : ℕ → ℤ) :
    diff s j (fun n => f n - g n) = fun n => diff s j f n - diff s j g n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [diff,ih,diff,diff]
    simp only [step]
    ring

theorem diff_scale (s j : ℕ) (f : ℕ → ℤ) (n u : ℕ) :
    diff s j (fun x => f (x*u)) n = diff s j f (n*u) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [diff,diff,step,step,ih,ih,mul_assoc]

/-- Interpolation uses successive differences. Each application supplies
one factor of b, even when v shares prime factors with a starting point. -/
theorem Orbit.interpolate (h : Orbit g P r L) (hv : PrimeProduct P v)
    (hn : 0 < n) (hu : 0 < u) (hl : (v^(r*b))^j*n ≤ L) (hl' : (v^(r*b))^j*u ≤ L)
    (he : ∀ k, 0 < k → k ≤ j → (b:ℤ)^j ∣
      contribution g ((v^(r*b))^k*n) - contribution g ((v^(r*b))^k*u)) :
    (b:ℤ)^j ∣ contribution g n - contribution g u := by
  let F (x : ℕ) := contribution g (x*n) - contribution g (x*u)
  have hd : (b:ℤ)^j ∣ diff (v^(r*b)) j F 1 := by
    unfold F
    simp only [diff_sub,diff_scale,one_mul]
    exact dvd_sub (h.differ hv hn hl) (h.differ hv hu hl')
  have hm := diff_recover F (fun k hk hh => by rw [mul_one]; exact he k hk hh) hd
  simpa [F] using hm

end PowerClasses
