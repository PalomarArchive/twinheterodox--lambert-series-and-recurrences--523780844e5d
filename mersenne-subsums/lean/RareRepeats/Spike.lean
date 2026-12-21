module

public import RareRepeats.Isolation

@[expose] public section
noncomputable section
namespace RareRepeats.Trial.Early
open Finset
open scoped Classical

variable {u v : Word} {J L E M p y n i : ℕ} {c : ℕ → ℤ}

theorem Single.step (hp : 0 < p) (st : Step u v J L E c) (hn : E ≤ n)
    (hs : Single u v J L p (n+1)) (hi : J ≤ i) (hl : i ≤ L) (he : n+1 = i*p) :
    c (n+1) = 2*c n + ((u i : ℤ) - v i) := by
  rw [← sub_eq_iff_eq_add']
  apply st.one hn hi hl ⟨p,he⟩
  intro d hd hdd hdi
  by_contra hne
  exact hdi (Nat.eq_of_mul_eq_mul_right hp ((hs d hd hdd hne).symm.trans he))

theorem Single.cases (hp : 0 < p) (st : Step u v J L E c) (hn : E ≤ n)
    (hs : Single u v J L p (n+1)) :
    c (n+1) = 2*c n ∨
    ∃ d, n+1 = d*p ∧ c (n+1) = 2*c n + ((u d : ℤ) - v d) := by
  by_cases h : ∀ d ∈ Icc J L, d ∣ n+1 → u d = v d
  · exact .inl (st.blank hn h)
  push Not at h
  obtain ⟨d,hd,hdiv,hne⟩ := h
  have he := hs d hd hdiv hne
  exact .inr ⟨d,he,hs.step hp st hn (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 he⟩

theorem spike (st : Step u v J L E c) (ey : E < y)
    (cu : ∀ d, u d ≤ 2) (cv : ∀ d, v d ≤ 2)
    (hp : 2 ≤ p) (hj : 0 < J) (hi : J ≤ i) (hl : i ≤ L)
    (diff : |(u i : ℤ) - v i| = 1) (hu' : u (i+1) ≤ 1) (hv' : v (i+1) ≤ 1)
    (hy : y = i*p)
    (hs : ∀ m, y ≤ m → m ≤ y+2*p-1+M → Single u v J L p m)
    (hc : |c (y+2*p-1+M)| ≤ 2^M) : False := by
  have hp' : 0 < p := by omega
  have hy' : 0 < y := hy.symm ▸ Nat.mul_pos (by omega) hp'
  apply detect (c:=c) hp _ _ _ _ hc
  · obtain _|y := y
    · omega
    have he := (hs (y+1) le_rfl (by omega)).step hp' st (by omega) hi hl hy
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at diff
    omega
  · rcases (hs (y+1) (by omega) (by omega)).cases hp' st (by omega) with h|⟨d,hd,_⟩
    · exact h
    have hdi : i < d := Nat.lt_of_mul_lt_mul_right (by omega : i*p < d*p)
    have := Nat.mul_le_mul_right p hdi
    rw [Nat.succ_mul] at this
    omega
  · intro n hn hn'
    rcases (hs (n+1) (by omega) (by omega)).cases hp' st (by omega) with h|⟨d,hd,h⟩
    · simp [h]
    have hdi : i < d := Nat.lt_of_mul_lt_mul_right (by omega : i*p < d*p)
    have hdi' : d < i+2 := Nat.lt_of_mul_lt_mul_right (by
      rw [add_mul]; omega : d*p < (i+2)*p)
    rw [show d = i+1 by omega] at h
    rw [abs_le]
    omega
  · intro n hn hn'
    rcases (hs (n+1) (by omega) (by omega)).cases hp' st (by omega) with h|⟨d,_,h⟩
    · rw [h,sub_self,abs_zero]; positivity
    have := cu d
    have := cv d
    have : (2:ℤ) ≤ 4^(p-1) := (by norm_num : (2:ℤ) ≤ 4^1).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [abs_le]
    omega

theorem records (st : Step u v J L E c) (cu : ∀ d, u d ≤ 2) (cv : ∀ d, v d ≤ 2)
    (ep : E < p*J) (hp : p.Prime) (hM : 1 ≤ M) (hJ : J = S+M) (hE : J ≤ E)
    (hroom : p*E+2*M+2*p+2 ≤ (p+1)*S) (hL : p*E+2*M+2*p ≤ L)
    (hu : ∀ m, E < m → m ≤ L → u m ≤ 1) (hv : ∀ m, E < m → m ≤ L → v m ≤ 1)
    (he : ∀ r, 2 ≤ r → r ≤ p → u (r*S+M-1) = v (r*S+M-1))
    (hc : ∀ m, J ≤ m → m ≤ p*E+2*M+2*p → |c m| ≤ 2^M)
    (hzero : ∀ m, p*J ≤ m → m ≤ L → u m = v m)
    (hi : J ≤ i) (hi' : i ≤ E) (diff : |(u i : ℤ) - v i| = 1)
    (hu' : u (i+1) ≤ 1) (hv' : v (i+1) ≤ 1) : False := by
  have hSE := Nat.mul_le_mul_left p (show S ≤ E by omega)
  have h := Nat.le_mul_of_pos_left E hp.pos
  have hIJ := Nat.mul_le_mul_left p hi
  have hIE := Nat.mul_le_mul_left p hi'
  have hji := Nat.le_mul_of_pos_left J hp.pos
  have hclose := enclose st hM hJ hE (by omega : p*E+2*M+2 ≤ (p+1)*S)
    (by omega : p*S+2*M ≤ L) hu hv he (fun m h1 h2 => hc m h1 (by omega)) hp.pos le_rfl
  apply spike st (y:=p*i) (by omega) cu cv hp.two_le (by omega : 0 < J) hi (by omega : i ≤ L) diff hu' hv'
    (mul_comm p i) _ (hc _ (by omega) (by omega))
  exact fun m h1 h2 => isolate hp hJ hE (by omega) hclose hzero (by omega) (by omega)

end RareRepeats.Trial.Early
