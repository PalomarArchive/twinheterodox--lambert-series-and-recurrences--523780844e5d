module

public import PrimeClasses.Tune

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset Filter
open PrimeProducts (tower envelope forbidden)
variable {ι : Type} [Fintype ι] {C : ι → Set ℕ} {U : Finset ι}

theorem obstruction (sep : separated C) (hp : primesOnly C) (hi : ∀ i, (C i).Infinite)
    (b : ℕ) (hb : 2 ≤ b) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ)
    (hu : ∃ i ∈ U, active I z i) (r : ℕ) (hr : 0 < r)
    (ht : ∀ n, ∃ w : ℤ, series C b I z n = w) :
    ∀ᶠ g in atTop, ¬Supply C U (wall g) (scale r g) (amount g) := by
  obtain ⟨w,u,hU,hlead⟩ := leading I z U hu
  obtain ⟨H,hH⟩ := realize sep hp hi u
  have hH' := Nat.pos_of_ne_zero hH.1.ne_zero
  let d := wt w u
  have hd : 0 < d := hlead.pos
  let A := bound I z u
  let B := 2 * slack u
  have hs : 1 ≤ B := by unfold B;linarith [slack_one u]
  obtain ⟨c,hc⟩ := exists_nat_gt (A+1)
  obtain ⟨l,hl⟩ := exists_nat_gt (B*A)
  let E := ∑' k, envelope (height I) k
  have hE : 0 ≤ E := tsum_nonneg fun k => by unfold envelope;positivity
  have hA : 0 ≤ B * mass I z * E := mul_nonneg (mul_nonneg (by linarith) (mass_nn _ _)) hE
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop (36*r),eventually_ge_atTop (Fintype.card ι),
    eventually_ge_atTop H,eventually_ge_atTop l,eventually_ge_atTop (2*deg u),
    window_size r (height I) hr,fit_scale b c d hb hd,tunable b c d w,
    error (height I) b (c+d) _ hb hA] with g hg hr' hι hh hl' hdeg hw hfit hw' herr
  intro s
  let T := tune b c d g
  obtain ⟨hspan,hsize,hceil,hcost⟩ := hw
  obtain ⟨hts,e,he,he',heq⟩ := hfit
  have hgm : g ≤ amount g := (Nat.le_self_pow (by decide : 2 ≠ 0) g).trans
    (Nat.lt_two_pow_self (n:=g^2)).le
  have hgt : g ≤ T := (Nat.le_self_pow (by decide : 4 ≠ 0) g).trans
    ((show g^4 ≤ span g by unfold span;omega).trans hts)
  have ht' : 1 ≤ T := by omega
  obtain ⟨S,t,m,hcard,hm,hb',ha,hw₀,htune⟩ := design g r T H w u s sep hp hr hg hr'
    (hι.trans hgm) hspan hH' (hh.trans hgm) hts hU hw' hH.2.2
  have hpos : 0 < span g := by unfold span;positivity
  obtain ⟨v,hv⟩ := near_multiple sep (d:=height I) (fun _ hj => le_sup (f:=deg) hj) hb hpos
    hsize hceil hcost hw₀ hm hb' ha ht
  have hv' : |markedValue C I z m (4*g) t| = |(form I z (counts C (m t+(4*g+1))):ℝ)| := by
    have hsign : |(t.2.2:ℝ)| = 1 := by exact_mod_cast (hb' t hm).2
    rw [markedValue,abs_mul,hsign,one_mul]
  have hl₀ : B*A ≤ (T:ℝ) := hl.le.trans (by exact_mod_cast (hl'.trans hgt))
  obtain ⟨hlow,hhigh⟩ := dominant hlead htune ht' (hdeg.trans hgt) hl₀
  refine forbidden _ ((T:ℝ)^d) _ A B _ v hs ?_ ?_ ?_ hv ?_
  · rw [hv'];exact hlow
  · rw [hv'];exact hhigh
  · rw [heq]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    apply hc.trans_le
    exact_mod_cast (Nat.lt_two_pow_self (n:=c)).le.trans
      ((Nat.pow_le_pow_left hb c).trans (Nat.pow_le_pow_right (by omega) (by omega : c ≤ 4*e+1)))
  · have hscale : (b:ℝ)^(4*g+1) = (b:ℝ)^(4*e+1) * ((T^d:ℕ):ℝ) := by
      rw [Nat.cast_pow];exact heq
    have he₀ := herr e (T^d) he' hscale
    rw [Nat.cast_pow] at he₀
    rw [hcard,Nat.cast_pow,Nat.cast_ofNat]
    unfold E at he₀
    convert he₀ using 1
    ring

end PrimeClasses
