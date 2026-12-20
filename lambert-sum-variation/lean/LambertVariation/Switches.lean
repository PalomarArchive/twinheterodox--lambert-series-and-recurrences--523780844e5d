module

public import LambertVariation.Window

@[expose] public section
noncomputable section
namespace LambertVariation.Ladder
open Finset Real Sieve Regime Congruence Filter
open scoped Classical

variable {a N H k K b d i : ℕ} {τ p : ℝ} {L : Ladder} {f : ℕ → ℤ}

structure Trial (L : Ladder) (i a N K H b : ℕ) (f : ℕ → ℤ) where
  U : Layout a N K H ⌊exp (L.low i)⌋₊
  T : Experiment U f b (exp (L.total i)) (L.y i)
  rows : U.tab.rows = range N
  root : (U.root:ℝ) ≤ exp (L.low i)
  base : ∀ l, (U.tab.base l:ℝ) ≤ exp (L.low i)
  short : ∀ l, ∀ j ∈ Icc 1 K, (U.tab.s l j:ℝ) ≤ exp (L.low i)
  small : ∀ j ∈ Icc 1 K, (T.q j:ℝ) ≤ exp (L.z i)

variable {S : Source L.regime f} (C : Supply S b d) (G : Trial L i S.a N (8*d) H b f)
  {E : Finset ℕ} {v : ℕ → ℕ}

theorem mask (hv : ∀ r ∈ range N, L.regime.ready i (rate N H C.k) E (v r) ∧
      S.reach b C.t d (v r))
    (hd : ∀ r ∈ range N, ∀ s ∈ range N, r ≠ s → Disjoint (v r).primeFactors (v s).primeFactors)
    (I : Finset ℕ) :
    ∃ B : Assignment G.U.tab ⌊exp (L.low i)⌋₊ C.t,
      ∀ r ∈ G.U.tab.rows, B.v r = if r ∈ I then v r else 1 := by
  rw [← G.rows] at hv hd
  let w (r) := if r ∈ I then v r else 1
  have h (r) (hr : r ∈ G.U.tab.rows) : 0 < v r := Nat.zero_lt_of_lt (hv _ hr).1.1.1
  refine ⟨⟨w,?_,?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro r hr
    unfold w;split;exact h r hr;exact Nat.one_pos
  · intro r hr q hq hq'
    unfold w at hq'
    split at hq'
    · have ht := (hv r hr).1.1.2.2 q (Nat.mem_primeFactors.mpr ⟨hq,hq',(h r hr).ne'⟩)
      have hu : exp (L.low i) < (q:ℝ) := (lt_log_iff_exp_lt (by exact_mod_cast hq.pos)).mp ht
      exact (Nat.floor_lt (exp_pos _).le).mpr hu
    exact (hq.not_dvd_one hq').elim
  · intro r hr s hs he
    unfold w
    split
    · split
      · exact (Nat.disjoint_primeFactors (h r hr).ne' (h s hs).ne').mp (hd _ hr _ hs he)
      exact Nat.coprime_one_right _
    exact Nat.coprime_one_left _
  intro r hr
  unfold w;split
  · exact (hv r hr).2.1
  simp;exact Nat.one_le_pow _ _ (by decide)

theorem size (hp : (rate N H C.k:ℝ)*p=L.total i)
    (hw : Window L i N H C.k C.D p τ)
    (hv : ∀ r ∈ range N, L.regime.ready i (rate N H C.k) E (v r) ∧
      S.reach b C.t d (v r))
    {I : Finset ℕ} {B : Assignment G.U.tab ⌊exp (L.low i)⌋₊ C.t}
    (he : ∀ r ∈ G.U.tab.rows, B.v r = if r ∈ I then v r else 1) :
    (G.U.W B:ℝ) ≤ exp (2*(N+1)*p) := by
  have hn := G.U.hN
  have hh : 0 < H := Nat.zero_lt_of_lt G.U.high
  have hg : 0 < (rate N H C.k:ℝ) := by unfold rate depth;positivity
  have hx (r) (hr : r ∈ G.U.tab.rows) : (B.v r:ℝ) ≤ exp p := by
    rw [he _ hr]
    split
    · have hu := (hv _ (G.rows ▸ hr)).1
      have ht : (rate N H C.k:ℝ)*log (v r) ≤ L.total i := hu.2
      exact (log_le_iff_le_exp (by exact_mod_cast Nat.zero_lt_of_lt hu.1.1)).mp
        (le_of_mul_le_mul_left (ht.trans_eq hp.symm) hg)
    exact_mod_cast (one_le_exp_iff.mpr ((L.ln i).trans hw.rest))
  have ha : (B.size:ℝ) ≤ exp ((N:ℝ)*p) := by
    rw [Assignment.size,Nat.cast_prod,exp_nat_mul]
    refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hx).trans_eq ?_
    rw [prod_const,G.T.full]
  rw [Layout.W,Nat.cast_pow,Nat.cast_mul,mul_assoc,two_mul,exp_add,← sq,add_mul,one_mul,exp_add,
    mul_comm (exp _)]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (G.root.trans (exp_le_exp.mpr hw.rest)) ha (by positivity) (by positivity)) _

variable {A : Sequence b f}

include G in
theorem reject (s : Setting A C N H) (hk : b ≤ 8*d) (hh : (H:ℝ) ≤ exp (L.low i))
    (hp : (rate N H C.k:ℝ)*p=L.total i)
    (hw : Window L i N H C.k C.D p τ)
    (hy : 3*L.y i ≤ L.low i) (hb : Experiment.cheap S.a N (8*d) H (L.y i))
    (hd : E.card ≤ C.D)
    (hE : ∀ z, L.regime.ready i C.k E z → ¬ S.stop b C.t d z)
    (hv : ∀ r ∈ range N, L.regime.ready i (rate N H C.k) E (v r) ∧
      S.reach b C.t d (v r))
    (hx : ∀ r ∈ range N, ∀ t ∈ range N, r ≠ t →
      Disjoint (v r).primeFactors (v t).primeFactors) : False := by
  apply Experiment.impossible G.T (A:=A) hk
  intro I
  obtain ⟨B,he⟩ := mask C G hv hx I
  have hfit : G.U.fits B := by
    refine Nat.coprime_prod_right_iff.mpr fun r hr => (B.large r hr).unit ?_ (Nat.le_floor G.root)
    exact Nat.mul_pos (Nat.mul_pos (wheel_pos ..) G.U.train.positive) G.U.tab.positive
  have hu := size C G hp hw hv he
  have hw' := (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3)).trans hw.sieve
  have hw'' : (G.U.W B:ℝ) ≤ exp τ :=
    le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) (G.U.W B)] :
      (G.U.W B:ℝ) ≤ 3*G.U.W B) (hw'.trans (exp_le_exp.mpr hw.possible))
  let J : Frame G.U B := ⟨τ,hw.pos,hfit,hw'',by exact_mod_cast hh.trans hw.long,
    fun r _ => by exact_mod_cast (G.base r).trans hw.long⟩
  refine G.T.receive s I hE ?_ J he hw.clear hw.fits ?_ hb ?_ (hy.trans hw.clear) hw' hw.volume ?_
  · rw [G.rows]; exact fun r hr => ⟨(hv r hr).1.1,(hv r hr).2⟩
  · refine le_trans ?_ hw.budget
    unfold Frame.cut
    change (N:ℝ)*(E.card*(5*exp (-(τ/((N:ℝ)*H)^2)))) ≤ _
    gcongr
  · intro r _ j hj
    have ht : G.U.tab.s r j ≤ length τ := by exact_mod_cast (G.short r j hj).trans hw.long
    exact ht.trans (Nat.le_mul_of_pos_left _ (by decide))
  intro j hj
  exact (mul_le_mul_of_nonneg_right (G.small j hj) (by positivity)).trans hw.bound

theorem no_trials (L : Ladder) (A : Sequence b f)
    (h : ∀ a K H : ℕ, 0 < a → 0 < K → K+1 ≤ H →
      ∀ᶠ i in atTop, Nonempty (Trial L i a (Mirror.number K) K H b f)) : False := by
  obtain ⟨S⟩ := Regime.source L.regime A
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((scales A S.a (Layout.balance S.a)).and Mirror.cheap)
  obtain ⟨d,hd,⟨C⟩⟩ := S.unbounded A (m+b)
  let N := Mirror.number (8*d)
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 3) (Mirror.dimensions _).1
  have hb := A.hb
  have hk : b ≤ 8*d := by omega
  obtain ⟨H,hH,hc⟩ := ((eventually_ge_atTop (8*d+1)).and
    (cut_exists (8*d) (2+2*(8*d)) (r:=Layout.tariff S.a N C.t)
      (by unfold Layout.tariff;positivity))).exists
  have hs := hm d (by omega)
  have s : Setting A C N H := ⟨hs.1 N hs.2,hH,hc⟩
  suffices ∀ᶠ _ in L.regime.along, False from this.exists.choose_spec
  filter_upwards [C.upper,C.family (range N) (rate N H C.k) C.D,
    L.later (L.exists_window hn (by omega : 0 < H) C.k C.D),
    L.later (h S.a (8*d) H S.ha (by omega) hH),
    L.later (L.yl 3),L.later (L.grows.eventually (Experiment.affordable S.a N (8*d) H)),
    L.later (L.higher.eventually (eventually_ge_atTop (H:ℝ)))] with i hi hj hw hg hy ht hh
  obtain ⟨E,he,hE⟩ := hi
  obtain ⟨v,hv,hx⟩ := hj E he
  obtain ⟨p,τ,hw,hp⟩ := hw
  exact reject C hg.some s hk (by linarith [add_one_le_exp (L.low i)]) hp hw hy ht he hE hv hx

end LambertVariation.Ladder
