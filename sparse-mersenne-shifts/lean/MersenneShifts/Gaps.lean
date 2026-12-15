module
public import MersenneShifts.Spike
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {u v : Word} {J L S E M p r m a : ℕ}

def selection (u : Word) (d : ℕ) := unitDigit (u d) 0

theorem selection_range (u : Word) (i : ℕ) : 0 ≤ selection u i ∧ selection u i ≤ 1 := by
  simpa [selection] using bit_range (u i) 0

theorem recover {d e : ℝ} (hd : plain d) (he : plain e)
    (h : unitDigit d 0 = unitDigit e 0) : d = e := by
  rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> norm_num [unitDigit] at *

theorem double_le {d : ℕ} (hd : d ∣ m) (hl : d < m) : 2*d ≤ m := by
  obtain ⟨q,hq⟩ := hd
  have h : 1 < q := Nat.lt_of_mul_lt_mul_left (by simpa [← hq] : d*1 < d*q)
  rw [hq,mul_comm]
  exact Nat.mul_le_mul_left d h

/-- A matching digit with M spare columns makes a clean interval rigid. -/
theorem gap_selection {b : ℕ} (hJ : J ≤ a) (hL : b+M ≤ L) (hab : a < b)
    (hdiv : ∀ m, a < m → m ≤ b+M → ∀ d ∈ Icc J L, d ∣ m → d < m → u d = v d)
    (he : selection u b = selection v b)
    (hc : |carry u v J L (b+M)| ≤ 2^M) :
    ∀ m, a < m → m ≤ b → selection u m = selection v m := by
  have hcol (n : ℕ) (hn : a ≤ n) (hn' : n < b+M) :
      carry u v J L (n+1) - 2 * carry u v J L n = selection u (n+1) - selection v (n+1) :=
    low_digit (by omega) (by omega) (hdiv _ (by omega) (by omega))
  obtain _|b := b
  · omega
  have hz : ∀ n, a ≤ n → n ≤ b → carry u v J L n = 0 := by
    intro n hn hn'
    apply reset hn' _ _ hc
    · intro k hk hk'
      rw [hcol _ (by omega) (by omega),abs_le]
      have := selection_range u (k+1)
      have := selection_range v (k+1)
      omega
    · have := hcol b (by omega) (by omega)
      omega
  intro m hm hm'
  rcases eq_or_lt_of_le hm' with rfl|hlt
  · exact he
  obtain _|m := m
  · omega
  have := hcol m (by omega) (by omega)
  have := hz m (by omega) (by omega)
  have := hz (m+1) (by omega) (by omega)
  omega

theorem gap {b : ℕ} (hJ : J ≤ a) (hL : b+M ≤ L) (hab : a < b)
    (hu : ∀ m, a < m → m ≤ b → plain (u m)) (hv : ∀ m, a < m → m ≤ b → plain (v m))
    (hdiv : ∀ m, a < m → m ≤ b+M → ∀ d ∈ Icc J L, d ∣ m → d < m → u d = v d)
    (he : selection u b = selection v b)
    (hc : |carry u v J L (b+M)| ≤ 2^M) :
    ∀ m, a < m → m ≤ b → u m = v m := by
  exact fun m hm hm' => recover (hu m hm hm') (hv m hm hm')
    (gap_selection hJ hL hab hdiv he hc m hm hm')

/-- Window k begins at k*S+M, so the h-fold dilation of that window
has at least M positions of clearance on the left for h ≥ 2. -/
def Enclosed (u v : Word) (J S E M r : ℕ) :=
  ∀ d, J ≤ d → d < r*S+M → u d ≠ v d →
    ∃ k, 1 ≤ k ∧ k < r ∧ k*S+M ≤ d ∧ d ≤ k*E

theorem dilation {d k h : ℕ} (hl : k*S+M ≤ d) (hr : d ≤ k*E)
    (hm : m = h*d) : (h*k)*S+h*M ≤ m ∧ m ≤ (h*k)*E := by
  rw [hm,mul_assoc,mul_assoc,← mul_add]
  exact ⟨Nat.mul_le_mul_left h hl,Nat.mul_le_mul_left h hr⟩

theorem enclose (hM : 1 ≤ M) (hJ : J = S+M) (hE : J ≤ E)
    (hroom : p*E+2*M+2 ≤ (p+1)*S) (hL : p*S+2*M ≤ L)
    (hu : ∀ m, E < m → m ≤ L → plain (u m)) (hv : ∀ m, E < m → m ≤ L → plain (v m))
    (he : ∀ r, 2 ≤ r → r ≤ p → selection u (r*S+M-1) = selection v (r*S+M-1))
    (hc : ∀ m, J ≤ m → m ≤ p*S+2*M → |carry u v J L m| ≤ 2^M)
    (hr : 1 ≤ r) (hp : r ≤ p) : Enclosed u v J S E M r := by
  induction r,hr using Nat.le_induction with
  | base =>
    intro d hd hd'
    simp only [one_mul] at hd'
    omega
  | succ r hr ih =>
    have hrp : r ≤ p := by omega
    have heq : r*E+2*M+2 ≤ (r+1)*S := by
      rw [Nat.succ_mul p S] at hroom
      rw [Nat.succ_mul r S]
      have h := Nat.mul_le_mul_right (E-S) hrp
      rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at h
      have := Nat.mul_le_mul_left r (show S ≤ E by omega)
      have := Nat.mul_le_mul_left p (show S ≤ E by omega)
      omega
    have he' : J ≤ r*E := hE.trans (Nat.le_mul_of_pos_left _ hr)
    have hr' := Nat.mul_le_mul_right S hp
    have hg : ∀ m, r*E < m → m ≤ (r+1)*S+M-1 → u m = v m := by
      have h := Nat.le_mul_of_pos_left E hr
      apply gap he' (by omega : (r+1)*S+M-1+M ≤ L) (by omega)
        (fun m h1 h2 => hu m (by omega) (by omega))
        (fun m h1 h2 => hv m (by omega) (by omega)) _ (he _ (by omega) hp) (hc _ (by omega) (by omega))
      intro m hm hm' d hd hdiv hdm
      by_contra hne
      have hd' : d < (r+1)*S+M := by have := double_le hdiv hdm; omega
      obtain ⟨k,_,_,hl,hu'⟩ : ∃ k, 1 ≤ k ∧ k ≤ r ∧ k*S+M ≤ d ∧ d ≤ k*E := by
        by_cases hds : d < r*S+M
        · obtain ⟨k,hk,hk',h1,h2⟩ := ih hrp d (mem_Icc.mp hd).1 hds hne
          exact ⟨k,hk,hk'.le,h1,h2⟩
        · have : d ≤ r*E := by
            have := double_le hdiv hdm
            have := Nat.mul_le_mul_left r (show S ≤ E by omega)
            rw [Nat.succ_mul r S] at hm'
            have := Nat.le_mul_of_pos_left S hr
            omega
          exact ⟨r,hr,le_rfl,by omega,this⟩
      obtain ⟨a,ha⟩ := hdiv
      have ha' : 2 ≤ a := Nat.lt_of_mul_lt_mul_left (by simpa [← ha] : d*1 < d*a)
      obtain ⟨h1,h2⟩ := dilation hl hu' (ha.trans (mul_comm d a))
      by_cases hka : a*k ≤ r
      · have := Nat.mul_le_mul_right E hka; omega
      have := Nat.mul_le_mul_right S (show r+1 ≤ a*k by omega)
      have := Nat.mul_le_mul_right M ha'
      omega
    intro d hd hd' hne
    by_cases hds : d < r*S+M
    · obtain ⟨k,hk,hk',hl,hu'⟩ := ih hrp d hd hds hne
      exact ⟨k,hk,by omega,hl,hu'⟩
    exact ⟨r,hr,by omega,by omega,le_of_not_gt (fun he => hne (hg d he (by omega)))⟩

end MersenneShifts.Stages.Binary
