module
public import MersenneShifts.Gaps
public import Mathlib.NumberTheory.Bertrand
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {u v : Word} {J L S E M p r m i : ℕ}

theorem isolate (hp : p.Prime) (hJ : J = S+M) (hE : J ≤ E)
    (hroom : p*E+2*M+2 ≤ (p+1)*S)
    (hclose : Enclosed u v J S E M p)
    (hzero : ∀ m, p*J ≤ m → m ≤ L → u m = v m)
    (hm : p*J ≤ m) (hm' : m < (p+1)*S) : Single u v J L p m := by
  have hp' := hp.two_le
  have hS := Nat.le_mul_of_pos_left S hp.pos
  have hS' := Nat.mul_le_mul_left p (show S ≤ J by omega)
  rw [Nat.succ_mul p S] at hm' hroom
  intro d hd hdiv hne
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  have hd' : u d ≠ v d := fun he => hne (by rw [he])
  have hdm : d < m := by
    have h := Nat.le_of_dvd (show 0 < m by omega) hdiv
    exact h.lt_of_ne (fun e => hd' (hzero d (by omega) hd2))
  have h := double_le hdiv hdm
  obtain ⟨k,_,hk,hl,hr⟩ := hclose d hd1 (by omega) hd'
  obtain ⟨a,ha⟩ := hdiv
  have ha' : 2 ≤ a := Nat.lt_of_mul_lt_mul_left (by simpa [← ha] : d*1 < d*a)
  obtain ⟨h1,h2⟩ := dilation hl hr (ha.trans (mul_comm d a))
  have he : a*k = p := by
    rcases lt_trichotomy (a*k) p with lt|eq|gt
    · have := Nat.mul_le_mul_right E lt
      rw [Nat.succ_mul (a*k) E] at this
      have := Nat.mul_le_mul_left p (show S ≤ E by omega)
      omega
    · exact eq
    · have := Nat.mul_le_mul_right S gt
      rw [Nat.succ_mul p S] at this
      omega
  have := hp.eq_one_or_self_of_dvd a ⟨k,he.symm⟩
  rwa [show p=a by omega]

/-- Two switched words cannot give the same record if the old digits at i
coincide, the next ones are ordinary, and both endpoints are close. -/
theorem records (hp : p.Prime) (hM : 1 ≤ M) (hJ : J = S+M) (hE : J ≤ E)
    (hroom : p*E+2*M+2*p+2 ≤ (p+1)*S) (hL : p*E+2*M+2*p ≤ L)
    (hu : ∀ m, E < m → m ≤ L → plain (u m)) (hv : ∀ m, E < m → m ≤ L → plain (v m))
    (he : ∀ r, 2 ≤ r → r ≤ p → selection u (r*S+M-1) = selection v (r*S+M-1))
    (hc : ∀ m, J ≤ m → m ≤ p*E+2*M+2*p → |carry u v J L m| ≤ 2^M)
    (hzero : ∀ m, p*J ≤ m → m ≤ L → u m = v m)
    (hi : J ≤ i) (hi' : i ≤ E) (hu4 : u i = 4) (hv1 : v i = 1)
    (hu' : plain (u (i+1))) (hv' : plain (v (i+1))) : False := by
  have hSE := Nat.mul_le_mul_left p (show S ≤ E by omega)
  have h := Nat.le_mul_of_pos_left E hp.pos
  have hIJ := Nat.mul_le_mul_left p hi
  have hIE := Nat.mul_le_mul_left p hi'
  have hji := Nat.le_mul_of_pos_left J hp.pos
  have hclose := enclose hM hJ hE (by omega : p*E+2*M+2 ≤ (p+1)*S)
    (by omega : p*S+2*M ≤ L) hu hv he (fun m h1 h2 => hc m h1 (by omega)) hp.pos le_rfl
  apply spike hp.two_le (by omega : 0 < J) hi (by omega : i ≤ L) hu4 hv1 hu' hv'
    (mul_comm p i) _ (hc _ (by omega) (by omega))
  exact fun m h1 h2 => isolate hp hJ hE (by omega) hclose hzero (by omega) (by omega)

theorem choose_prime {t C : ℕ} (hj : 0 < J) (ht : 8*J < 5*t) (ht' : t ≤ C*J) :
    ∃ p, p.Prime ∧ p ≤ 2*C ∧ 4*t+J ≤ 4*(p*J) ∧ 4*(p*J)+J ≤ 8*t := by
  let a := (4*t+J-1)/(4*J)
  have ha : a*(4*J) ≤ 4*t+J-1 := Nat.div_mul_le_self _ _
  have hb : 4*t+J-1 < (a+1)*(4*J) := Nat.lt_mul_div_succ _ (by omega) |>.trans_eq (mul_comm _ _)
  rw [Nat.succ_mul a] at hb
  have h1 : 1 ≤ a := by
    apply Nat.le_div_iff_mul_le (by omega : 0 < 4*J) |>.mpr
    omega
  have h2 : a ≤ C := by
    by_contra! h
    have := Nat.mul_le_mul_right (4*J) h
    rw [Nat.succ_mul C, mul_left_comm C] at this
    omega
  obtain ⟨p,hp,hpa,hpa'⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have hl := Nat.mul_le_mul_right (4*J) hpa
  rw [Nat.succ_mul a, mul_left_comm p] at hl
  refine ⟨p,hp,by omega,by omega,?_⟩
  rcases eq_or_lt_of_le h1 with h|h
  · rw [show p=2 by omega]
    omega
  have hle : p < 2*a := by
    exact lt_of_le_of_ne hpa' (fun e => by
      have := hp.eq_one_or_self_of_dvd 2 ⟨a,e⟩
      omega)
  have := Nat.mul_le_mul_right (4*J) hle
  rw [Nat.succ_mul p,mul_left_comm p,mul_assoc] at this
  omega
end MersenneShifts.Stages.Binary
