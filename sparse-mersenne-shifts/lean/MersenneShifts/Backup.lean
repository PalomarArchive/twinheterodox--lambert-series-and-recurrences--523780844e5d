module
public import MersenneShifts.Grid
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

variable {x : ℝ} {u v : Word} {s t q : ℕ}

theorem normalized {s t : ℕ} (ht : 2*s < t) :
    (3*z (2*s)^2 + 15*z (2*s)^3) / z t^2 =
      3*4^(t-2*s) + 15*((4:ℝ)^t / 4^(3*s)) := by
  have e (i : ℕ) : z i^2 = (4^i:ℝ)⁻¹ := by
    rw [z,← pow_mul,mul_comm i,pow_mul,← inv_pow]
    norm_num
  have hh : z (2*s)^3 = z (3*s)^2 := by
    rw [z,z,← pow_mul,← pow_mul,show 2*s*3=3*s*2 by omega]
  rw [hh,e (2*s),e (3*s),e t,show (4:ℝ)^(t-2*s) = 4^t / 4^(2*s) by
    rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel ht.le]]
  rw [div_inv_eq_mul]
  ring

theorem no_retry_failure (hs : 6 ≤ s) (ht : 2*s < t) (ht' : t+4 ≤ 2*(2*s))
    {d : ℝ} (hd : 0 ≤ d) (hd' : d < ordinary t - tail t)
    (he : x - totalAt u t = correction (2*s) - d - correction t)
    (hq : q+4 ≤ 2*t) (hf : Failed x u v t q) : False := by
  obtain ⟨h1,h2,h3⟩ := delta_short (by omega : 12 ≤ t)
  obtain ⟨hl,hu⟩ := delta_poly (by omega : 5 ≤ 2*s)
  have hp := sq_pos_of_pos (zp t)
  obtain ⟨k,hk,hk'⟩ := failed_grid hf (by omega) ht ht' hq
    (by linarith [(delta_short (by omega : 12 ≤ 2*s)).2.1])
  have hsmall : 256 * z (2*s)^4 ≤ z t^2 := by
    have hb : 16 * z (2*s)^2 ≤ z t := by
      have hh := za ht'
      rw [double_z,z,z,pow_add (1/2:ℝ) t 4] at hh
      unfold z
      linarith
    nlinarith [sq_le_sq' (show -(z t) ≤ 16 * z (2*s)^2 by linarith [zp t,sq_nonneg (z (2*s))]) hb]
  let y := (3*z (2*s)^2 + 15*z (2*s)^3) / z t^2
  have hlo : 16*(k:ℝ)+2 < y := by
    unfold y
    rw [lt_div_iff₀ hp]
    linarith
  have hhi : y < 16*(k:ℝ)+15/4 := by
    unfold y
    rw [div_lt_iff₀ hp]
    linarith
  obtain ⟨a,ha⟩ := barred hs ht
  dsimp only at ha
  rw [← normalized ht] at ha
  change (0 ≤ y - 16*a ∧ y - 16*a ≤ 2) ∨ (15/4 ≤ y - 16*a ∧ y - 16*a ≤ 16) at ha
  rcases lt_trichotomy k a with h|h|h
  · have : (k:ℝ)+1 ≤ a := by exact_mod_cast h
    rcases ha with h'|h' <;> linarith
  · subst a; rcases ha with h'|h' <;> linarith
  · have : (a:ℝ)+1 ≤ k := by exact_mod_cast h
    rcases ha with h'|h' <;> linarith

def replaceLast (u : Word) (n i : ℕ) : ℝ := if i = n then 4 else u i

theorem replace_total {n : ℕ} (h : u n = 1) :
    totalAt (replaceLast u n) n = totalAt u n + correction n := by
  have he : ∀ i ≤ n, value i (replaceLast u n i) =
      value i (u i) + if i = n then correction n else 0 := by
    intro i _
    by_cases hi : i = n
    · subst i
      rw [h,replaceLast,ite_eq_left rfl,ite_eq_left rfl,correction]
      push_cast
      rw [show value n 1 = ordinary n by simp [value,ordinary]]
      ring
    · simp [replaceLast,hi]
  unfold totalAt
  rw [Finset.sum_congr rfl (fun i hi => he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))),
    Finset.sum_add_distrib]
  simp

/-- The switch can be made at the end of the standard block or at a later selected
position. The modified word reaches the next permitted failure using ordinary digits. -/
theorem backup (hs : 6 ≤ s) (hl : u (2*s) = 1)
    (hr : z (2*s)/16 < x - totalAt u (2*s)) (hu : x - totalAt u (2*s) ≤ tail (2*s)) :
    ∃ j v w, 2*s ≤ j ∧ j+4 ≤ 2*(2*s) ∧ Plain u v (2*s) j ∧ v j = 1 ∧
      FitsTail x v j ∧ Plain (replaceLast v j) w j (2*j-4) ∧ FitsTail x w (2*j-4) := by
  let n := 2*s
  have hn : 12 ≤ n := by unfold n; omega
  obtain ⟨h1,h2,_⟩ := delta_short hn
  have hp := zp n
  have hz : z n ≤ 1/4096 := by have := za hn; norm_num [z] at this; exact this
  have hf : FitsTail x (replaceLast u n) n := by
    change u n = 1 at hl
    change z n / 16 < x - totalAt u n at hr
    change x - totalAt u n ≤ tail n at hu
    unfold FitsTail
    rw [replace_total hl]
    constructor <;> nlinarith
  rcases attempt hf (by omega : n ≤ 2*n-4) with ⟨w,hw,hw'⟩|⟨t,ht,v,hv⟩
  · exact ⟨n,u,w,le_rfl,by change n+4 ≤ 2*n; omega,
      ⟨fun i _ => rfl,fun i h hi => (h.not_ge hi).elim⟩,hl,⟨by linarith [zp (2*s)],hu⟩,hw,hw'⟩
  let v' : Word := fun i => if i ≤ n then u i else v i
  have ht1 := hv.later
  have ht2 : t+4 ≤ 2*n := by omega
  have hv' : Plain u v' n t := by
    refine ⟨fun i hi => by simp [v',hi], fun i hi hi' => ?_⟩
    simpa [v',hi.not_ge] using hv.plain.2 i hi hi'
  have hlast : v' t = 1 := by simp [v',ht1.not_ge,hv.last]
  have he : totalAt v t = totalAt v' t + correction n := by
    have he' : ∀ i ≥ n, totalAt v i = totalAt v' i + correction n := by
      intro i hi
      induction i,hi using Nat.le_induction with
      | base => rw [agree_total hv.plain.1,agree_total hv'.1,replace_total hl]
      | succ i hi ih =>
        rw [step_total,step_total,ih,show v' (i+1) = v (i+1) by simp [v',hi.not_gt]]
        ring
    exact he' t ht1.le
  let d := totalAt v t - x
  have hd : 0 ≤ d := sub_nonneg.mpr hv.lower
  have hd' : d < ordinary t - tail t := hv.upper
  have he' : x - totalAt v' t = correction n - d := by unfold d; linarith
  obtain ⟨hl',hu',hdlt⟩ := delta_short (by omega : 12 ≤ t)
  have hsmall : z t ≤ z n / 2 := by rw [← zs]; exact za ht1
  have hsmall' : 16 * z n^2 ≤ z t := by
    have hh := za ht2
    rw [double_z,z,z,pow_add (1/2:ℝ) t 4] at hh
    unfold z
    linarith
  have hp' := zp t
  have hq : z t^2 ≤ z n^2 / 4 := by nlinarith
  have htpos := (tail_bounds t).1
  have hvfit : FitsTail x v' t := by unfold FitsTail; constructor <;> nlinarith
  have hr' : x - totalAt (replaceLast v' t) t = correction n - d - correction t := by
    rw [replace_total hlast]; linarith
  have hfit : FitsTail x (replaceLast v' t) t := by unfold FitsTail; constructor <;> nlinarith
  rcases attempt hfit (by omega : t ≤ 2*t-4) with ⟨w,hw,hw'⟩|⟨q,hq',w,hw⟩
  · exact ⟨t,v',w,ht1.le,ht2,hv',hlast,hvfit,hw,hw'⟩
  · exact (no_retry_failure hs ht1 ht2 hd hd' hr' (by omega) hw).elim

end MersenneShifts.Stages
