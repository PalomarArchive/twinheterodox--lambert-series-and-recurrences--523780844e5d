module

public import PowerClasses.Truncate

@[expose] public section
noncomputable section
namespace PowerClasses.Layers
open Filter Finset Polynomial
open scoped Classical

variable {a : ℕ → ℤ} {s t : Finset ℕ} {c d : ℕ → ℤ} {r : ℕ} {A B : ℕ → Bool}

theorem reflected (A : ℕ → Bool) (i : ℕ) :
    layer (reflect A) (i+2) = layer (digit A) (i+2) := by
  ext n
  by_cases hn : Odd n
  · have h (j : ℕ) : ¬Odd (2^(j+1)*n) :=
      Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
        ((dvd_pow_self 2 (by omega : j+1 ≠ 0)).trans (dvd_mul_right ..)))
    rw [at_odd hn,at_odd hn]
    unfold reflect dil odds
    have hd : 2 ∣ 2^(i+2)*n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (h (i+1)))
    have he : 2^(i+2)*n/2 = 2^(i+1)*n := by rw [pow_succ',mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    simp [hd,he,h i,h (i+1)]
  rw [at_even hn,at_even hn]

theorem periodic_step (ha : Classes A r) (hr : 0 < r) (hp : mask A r = C (O A))
    (hs : ∀ i ∈ s, 0 < i) (ht : ∀ i ∈ t, Odd i) (hd : ¬∀ i ∈ t, d i = 0)
    (hf : {n | group s t c d B n ≠ 0}.Finite) (hz : ∀ n, 0 < n → group s t c d A n = 0) :
    ∃ N, ∀ i, N ≤ i → layer (difference r (digit B)) (i+1) = layer (difference r (digit B)) i := by
  obtain ⟨M,hm,he⟩ := identity ha hs ht hz
  have ho : O A ≠ 0 := by
    intro ho
    rw [ho,map_zero] at hp
    have h := mask_track ha
    rw [hp] at h
    obtain ⟨n,hn,hA⟩ := ha.1
    have hh : ∃ n, 0 < n ∧ A n = true := ⟨n,hn,hA⟩
    obtain ⟨hy,ht'⟩ := Nat.find_spec hh
    have he' := h.read tracks_zero hy
    unfold difference dil at he'
    have hl : 1 < 2^r := one_lt_pow₀ (by decide) hr.ne'
    split at he'
    next hdiv =>
      have hm' := Nat.div_pos (Nat.le_of_dvd hy hdiv) (by positivity)
      have hmin := Nat.find_min hh (Nat.div_lt_self hy hl)
      simp [digit,hy.ne',ht',hm'.ne',show A (Nat.find hh/2^r) = false by
        by_contra! h'; exact hmin ⟨hm',by simpa using h'⟩] at he'
    simp [digit,hy.ne',ht'] at he'
  rw [hp,map_mul,← mul_assoc] at he
  have hm' := mul_right_cancel₀ (C_ne_zero.mpr ho) he
  have hact := action ht (@hm) hm' (digit B)
  have hh (i : ℕ) :
      layer (fun n => mix s c (digit B) n + mix t d (digit B) n) i =
        layer (mix t d (fun j => 2*difference 1 (difference r (digit B)) j)) i := by
    ext n
    by_cases hn : Odd n
    · have h0 : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hn
      rw [at_odd hn,at_odd hn,hact _ (by positivity)]
    rw [at_even hn,at_even hn]
  obtain ⟨N,hN⟩ := tail_zero hf
  refine ⟨N+1,?_⟩
  rintro (_|i) hi
  · omega
  have h0 := hN (i+2) (by omega)
  unfold group at h0
  rw [add_layer,D_mul ht,reflected,← D_mul ht,← add_layer,hh,D_mul ht] at h0
  have h1 := (mul_eq_zero.mp h0).resolve_left (D_ne ht hd)
  let g := difference r (digit B)
  have h2 : layer (fun j => 2*difference 1 g j) (i+2) =
      2*(layer g (i+2)-layer g (i+1)) := by
    simp only [two_mul,add_layer,difference,sub_layer,layer_shift]
  rw [h2] at h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))

theorem no_drift (hr : 0 < r) (B : ℕ → Bool) {N : ℕ}
    (h : ∀ i, N ≤ i → layer (difference r (digit B)) (i+1) = layer (difference r (digit B)) i)
    {i t : ℕ} (hi : N ≤ i) (ht : Odd t) : B (2^r*(2^i*t)) = B (2^i*t) := by
  let g := difference r (digit B)
  have h' (j : ℕ) (hj : N ≤ j) (k : ℕ) : layer g (j+k) = layer g j := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc,h _ (by omega),ih]
  have he := h' (i+r) (by omega) r
  have hv : g (2^(i+r+r)*t) = g (2^(i+r)*t) := by
    have hh : (g (2^(i+r+r)*t):ℂ) = (g (2^(i+r)*t):ℂ) := by
      rw [← at_odd ht,← at_odd ht,he]
    exact_mod_cast hh
  have h0 : 0 < t := Nat.pos_of_ne_zero fun h => by simp [h] at ht
  have h1 (j : ℕ) : g (2^(j+r)*t) = digit B (2^r*(2^j*t))-digit B (2^j*t) := by
    simp [g,difference,dil,add_comm j r,pow_add,mul_assoc]
  rw [h1,h1,show 2^(i+r)*t = 2^r*(2^i*t) by rw [add_comm i,pow_add,mul_assoc]] at hv
  simp [digit,h0.ne'] at hv
  split_ifs at hv <;> first | omega | grind

end PowerClasses.Layers
