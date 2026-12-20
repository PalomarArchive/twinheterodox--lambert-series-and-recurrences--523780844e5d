module

public import ReciprocalMass.Conditions

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve.Conditions
open Finset Real Filter Scale
open scoped Classical Topology

variable {a : ℕ → ℤ} {r : Record a} {t K δ : ℝ} {B : Conditions r t K δ}
  {d : ℕ → ℕ} {site : ℕ} (h : B.FitsList d site)

include h
theorem divides {j : ℕ} (hj : j ≤ B.J) : d j ∣ wheel B.D := by
  refine wheel_dvd (h.pos j) ((h.cap j (hj.trans B.horizon)).trans ?_) (h.primes j hj)
  exact (Nat.le_mul_of_pos_left _ (by have := B.oneD; omega)).trans (B.size_bound hj)

theorem gcd_le {j n : ℕ} (hj : j ≤ B.H) (hn : n ≡ site [MOD wheel B.D]) :
    Nat.gcd (n+j) (wheel B.D) ≤ r.size * (j+1)^3 :=
  (Nat.le_of_dvd (h.pos _) (h.tracks.divides j hn)).trans (h.cap j hj)

theorem small_gcd {j n : ℕ} (hj : j ≤ B.H) (hn : n ≡ site [MOD wheel B.D]) :
    (Nat.gcd (n+j) (wheel B.D):ℝ) ≤ cap r.size j := by
  unfold cap
  exact_mod_cast gcd_le h hj hn

theorem extra {j n e : ℕ} (hj : j ≤ B.J) (hn : n ≡ site [MOD wheel B.D])
    (hs : e ∈ B.S) (hd : e ∣ n+j) (hr : Rough B.Z (rest (wheel B.D) e)) : e ∈ B.U := by
  refine mem_filter.mpr ⟨hs,hr,?_⟩
  have hv := Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left e (wheel B.D)) hd)
    (Nat.gcd_dvd_right e (wheel B.D))
  have hl := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (wheel_pos _)) hv
  refine (Nat.cast_le.mpr hl).trans ((small_gcd h (hj.trans B.horizon) hn).trans
    (le_trans ?_ B.product))
  unfold cap
  gcongr

theorem close_of_list {b F : ℕ} {ε : ℝ}
    (hb : 2 ≤ b) (ha : ∀ e, |a e| ≤ F) (hw : AllWhole b (contribution a))
    (he : 0 < ε) (hδ : 40*F*r.size*δ*totalKernel < ε/2)
    (hS : mass (support a) (radius t) ≤ B.P)
    (hU : ∑ e ∈ B.U, unitMass e ≤ B.R) : close a b d B.J ε := by
  have ht := B.ht
  have hp : 0 < B.P := zero_lt_one.trans_le B.power
  obtain ⟨u,hu,hut,h₀,h₁,h₂⟩ := zones ht hp B.pos (by positivity : 0 < t/1024)
    B.S B.U (dues d B.J (wheel B.D)) (width t) (fun _ _ => dues_nn ..) hS hU h.price
  let A : Reading := {
    t := t
    J := B.J
    D := B.D
    Z := B.Z
    W := wheel B.D
    L := Nat.factorial ⌊radius t⌋₊
    d := d
    U := B.U
    large := B.large
    short := B.short
    few := (mul_le_mul_of_nonneg_left B.short (by norm_num : (0:ℝ) ≤ 8)).trans B.few_exp
    safe := B.twice
    order := B.order
    medium_size := B.medium
    medium_low := Nat.lt_floor_add_one _
    medium_bill := (raw_bill B.J _ (by linarith [B.large] : 1 ≤ t) B.high).trans B.bill
    divides := ⟨Nat.factorial_pos _,fun _ hd hd' => Nat.dvd_factorial hd hd'⟩
    covered := B.covered
    loc := fun e he => ⟨(mem_filter.mp he).2.1,(B.memS.mp (mem_filter.mp he).1).2.1⟩
    budget := by linarith [h.price]
    u := u
    lower := hu
    upper := hut
    margin := B.margin
    high := B.high
    pos := wheel_pos _
    small := wheel_le B.small
    prime := fun _ hp' hD => wheel_large hp' hD
    zones := fun y hy => (h₂ y hy).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ ht).mpr (by linarith)) (sub_nonneg.mpr hy))
    coeff := a
    site := site
    H := B.H
    P := B.P
    C := r.size
    δ := δ
    r := 16*B.R/t
    r₀ := 16*B.P/t
    S := B.S
    shortH := B.horizon
    inside := B.inside.trans (div_le_div_of_nonneg_right (radius_mono hu) (by norm_num))
    power := B.power
    const := by exact_mod_cast r.size_pos
    smallD := B.oneD
    bigD := B.big
    rpos := by have := B.pos; positivity
    rlow := B.low
    rwidth := B.wide
    r₀pos := by positivity
    r₀low := (div_le_iff₀ ht).mpr (by nlinarith [B.large])
    global_mass := hS
    zone := h₀
    local_zone := h₁
    full := fun _ hv he' hv' => B.memS.mpr ⟨hv,he'.le.trans (radius_mono hut),hv'⟩
    entry := fun _ hj _ hn => small_gcd h (mem_Icc.mp hj).2 hn
    prescribed := fun _ hj _ hn => h.tracks.equal hn (divides h (mem_Icc.mp hj).2)
    extra := fun _ hj _ hn _ hs hd _ hr => extra h (mem_Icc.mp hj).2 hn hs hd hr
    precision := fun _ hj _ hn _ hp' hp'' => precise
      ((Nat.mul_le_mul_left _ (gcd_le h ((mem_Icc.mp hj).2.trans B.horizon) hn)).trans
        (B.size_bound (mem_Icc.mp hj).2)) hp' hp''
  }
  exact A.approximate hb ha hw B.far B.fall he hδ

end ReciprocalMass.Sieve.Conditions
