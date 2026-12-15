module
public import MersenneShifts.Band
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {j L M C T p m d y q n r l : ℕ} {u v : Word} {S V : Finset ℕ} {x : ℝ}

def Safe (S : Finset ℕ) (j p D : ℕ) := ∀ i ∈ S, ¬ Risk j D i p

theorem safe_eq {D i k : ℕ} (hs : Safe S j p D) (hi : i ∈ S) (hk : 1 ≤ k)
    (hl : p*j ≤ k*i) (hu : k*i ≤ p*j+D) : k=p :=
  Classical.byContradiction (fun h => hs i hi ⟨k,hk,h,hl,hu⟩)

theorem Frame.prime_column (h : Frame u v S V j L C M T)
    (hp : p.Prime) (hp' : p ≤ C) (hs : Safe S j p (band M C))
    (hT : p*j+band M C ≤ 2*T) (hy : p*j ≤ y) (hy' : y ≤ p*j+2*p+M)
    (he : u y = v y) : Single u v j L p y := by
  have hb := h.scale.space
  dsimp only at hb
  have hl := h.room
  have hsize := h.scale.size
  have hj := h.size
  have hjp : 0 < j := by have := h.scale.fits.2; omega
  intro i hi hd hne
  have he' : u i ≠ v i := fun e => hne (by rw [e])
  have hi' := (mem_Icc.mp hi).1
  obtain ⟨k,hk⟩ := hd
  have hk1 : 2 ≤ k := by
    by_contra! hlt
    have := Nat.le_mul_of_pos_left j hp.pos
    interval_cases k
    · rw [mul_zero] at hk; omega
    · rw [mul_one] at hk; exact he' (hk ▸ he)
  rw [mul_comm i k] at hk
  have hiy : 2*i ≤ y := (Nat.mul_le_mul_right i hk1).trans hk.ge
  have hk' : k ≤ C := by
    apply Nat.le_of_mul_le_mul_right _ hjp
    have := Nat.mul_le_mul_left k hi'
    omega
  by_cases hiS : i ∈ S
  · have heq : k = p := safe_eq hs hiS (by omega) (by omega) (by omega)
    rw [hk,heq,mul_comm]
  obtain ⟨hu,hv⟩ := h.changes i hi' (by omega) hiS
  have hg : diff u v i ≠ 0 := fun e => he' (recover hu hv (sub_eq_zero.mp e))
  obtain ⟨a,ha,b,hb',h1,h2⟩ := h.trace le_rfl i hi' (by omega) (by omega) hg
  have h1' := Nat.mul_le_mul_left k h1
  have h2' := Nat.mul_le_mul_left k h2
  rw [mul_add] at h2'
  have := Nat.mul_le_mul_right (radius M C) hk'
  have hk2 : k*b = p := by
    apply safe_eq hs ha (by have := Nat.mul_le_mul hk1 hb'; omega)
    · rw [mul_assoc]; omega
    · rw [mul_assoc]; omega
  have heq := hp.eq_one_or_self_of_dvd k ⟨b,hk2.symm⟩
  have := Nat.mul_le_mul_left k hb'
  rw [hk2] at this
  omega

theorem Frame.finish (h : Frame u v S V j L C M T)
    (h1 : Side x u S j q n) (h2 : Side x v S j r l) (hn : 5*T ≤ n) (hl : 5*T ≤ l)
    (hu : (choices x u j n).card ≤ M) (hv : (choices x v j l).card ≤ M)
    (hfour : u j = 4) (hone : v j = 1) (hu' : plain (u (j+1))) (hv' : plain (v (j+1)))
    (hblock : ∀ i, T < i → i ≤ 2*T-2 → u i = 1 ∨ v i = 1)
    (hbig : 2^256*j ≤ T) (hcost : S.card ≤ 550) : False := by
  have hsl := h.scale.size
  have hj := h.size
  have hl' := h.room
  obtain ⟨hc,hm,_,_⟩ := h.scale.basic
  have hpos := h.scale.fits.2
  obtain ⟨p,hp,hp3,hpc,hpt,hpt',hs⟩ :=
    avoid (by omega : 0 < j) hbig (by omega) hcost h.first h.scale.fits.1
  have hb := h.scale.space
  dsimp only at hb
  have hpj := Nat.mul_le_mul_right j hp3
  have hy : p*j+band M C ≤ 2*T := by omega
  have he : (choices x u j n ∪ choices x v j l).card ≤ 2*M := by
    apply (card_union_le _ _).trans; omega
  obtain ⟨y,hy1,hy2,hye,hyg⟩ := h.anchor he hpc (by omega) hy
  have hclean : ∀ i, p*j ≤ i → i ≤ y → i ∉ S := by
    intro i hi hi' hsi
    exact hs i hsi ⟨1,le_rfl,by omega,by rw [one_mul]; omega,by rw [one_mul]; omega⟩
  have hyy : u y = 1 ∧ v y = 1 := by
    have he1 := hclean y (by omega) le_rfl
    obtain ⟨hup,hvp⟩ := h.changes y (by omega) (by omega) he1
    have hEq := recover hup hvp (sub_eq_zero.mp hyg)
    have := (Nat.mul_le_mul_right (band M C) (show 2 ≤ C by omega)).trans_lt h.scale.fits.1
    rcases hblock y (by omega) (by omega) with h'|h' <;> constructor <;> linarith
  apply spike hp.two_le (by omega : 0 < j) le_rfl (by omega : j ≤ L) hfour hone hu' hv'
    (mul_comm p j) _ (h.bound _ (by omega) (by omega))
  intro m hm1 hm2
  apply h.prime_column hp hpc hs hy hm1 (by omega)
  have nh : ∀ d, m ≤ d → d ≤ y → d ∉ S := fun d hd hd' => hclean d (by omega) hd'
  simp only [mem_union,not_or] at hye
  have hmu : u m = 1 := by
    by_contra hno
    have := h1.omitted (by omega) (by omega) (by omega) nh hye.1 hno
    linarith [hyy.1]
  have hmv : v m = 1 := by
    by_contra hno
    have := h2.omitted (by omega) (by omega) (by omega) nh hye.2 hno
    linarith [hyy.2]
  rw [hmu,hmv]

end MersenneShifts.Stages.Binary
