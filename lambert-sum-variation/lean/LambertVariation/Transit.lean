module

public import LambertVariation.Stations

@[expose] public section
noncomputable section
namespace LambertVariation.Ladder
open Finset Real Filter Congruence Walk Mirror
open scoped Classical

variable {L : Ladder} {i a N K H b : ℕ} {f : ℕ → ℤ}

theorem build (D : Faults L i K (limit a N K H) f) (hb : 2 ≤ b)
    (ha : 0 < a) (hn : 0 < N) (hK : K+1 ≤ H) (hy : 1 ≤ L.y i)
    (hz : 12*L.y i ≤ L.low i) (hh : (H:ℝ) ≤ exp (L.y i))
    (hl : (10*N+1:ℝ)*L.y i ≤ L.low i)
    (hq : (D.modulus b:ℝ) ≤ exp (L.y i/4))
    (he : 2*exp (L.z i) ≤ exp (L.y i/4))
    (P : Roster N K H (D.modulus b) (L.y i)) :
    Nonempty (Trial L i a N K H b f) := by
  have hc : (D.core b:ℝ) ≤ exp (L.y i/4) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (D.positive b) (D.part b))).trans hq
  have hu := P.unit hy (D.pos b) hc
  let U : Layout a N K H ⌊exp (L.low i)⌋₊ := {
    hub := (hub ha N (K+1) H).some
    train := D.train b
    tab := P.tab
    α := P.tab.p 0
    high := hK
    few := by rw [P.rows,card_range]
    hN := hn
    spread := P.spread hy hz hh hK
    unit := hu 0
    wc := D.cop b
    lc := Nat.coprime_prod_right_iff.mpr fun k _ => (hu k).symm
    shift := fun k _ => P.shift (D.divides b) k
  }
  have ht (j) (hj : j ∈ Icc 1 K) : (((D.train b).m j).divisors.card:ℝ) ≤ exp (L.y i/4) := by
    have hd := ((D.train b).part hj).trans ((dvd_mul_left _ (wheel a N (K+1) H)).trans
      (D.part b))
    exact (Nat.cast_le.mpr ((Nat.card_divisors_le_self _).trans
      (Nat.le_of_dvd (D.positive b) hd))).trans hq
  let T : Experiment U f b (exp (L.total i)) (L.y i) := {
    q := D.q
    h := D.h
    E := D.E
    hb := hb
    prime := P.prime
    narrow := P.narrow
    same := fun k m _ hj => (P.modQ k m).of_dvd
      ((dvd_prod_of_mem D.h hj).trans (dvd_mul_left _ _))
    mass := fun j hj => (D.mass j hj).trans he
    cost := ht
    test := D.test
    power := fun _ _ => rfl
    few := P.few
    full := by change P.tab.rows.card=N;rw [P.rows,card_range]
  }
  have hs := P.short hy hz hh
  refine ⟨⟨U,T,P.rows,P.price hc hl hy,?_,fun l j hj =>
    hs l j ((mem_Icc.mp hj).2.trans (Nat.le_of_succ_le hK)),D.small⟩⟩
  intro l
  simpa [Labels.s] using hs l 0 (Nat.zero_le H)

theorem trials (L : Ladder) (hb : 2 ≤ b) (hr : Mesh.Removal)
    (h : ∀ K w : ℕ, 0 < K → ∀ᶠ i in atTop, Nonempty (Faults L i K w f))
    (a K H : ℕ) (ha : 0 < a) (hk : 0 < K) (hh : K+1 ≤ H) :
    ∀ᶠ i in atTop, Nonempty (Trial L i a (number K) K H b f) := by
  let N := number K
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 3) (dimensions _).1
  let r := 2*Mesh.speed N
  have hr' : 4 ≤ r := by unfold r;linarith [Mesh.fast N]
  filter_upwards [h K (limit a N K H) hk,L.zy (Faults.charge a N K H b*r),
    L.zy 8,L.yl 12,L.yl (10*N+1:ℝ),L.grows.eventually (eventually_ge_atTop 1),
    L.grows.eventually (eventually_ge_atTop (H:ℝ)),L.grows.eventually (roster K H hr)]
      with i hi hm he hz hl hy hH hp
  obtain ⟨D⟩ := hi
  have hq : (D.modulus b:ℝ) ≤ exp (L.y i/r) := by
    apply (D.bound hb).trans
    rw [exp_le_exp,le_div_iff₀ (by linarith : 0 < r)]
    linarith
  obtain ⟨P⟩ := hp (D.modulus b) (D.positive b) hq
  have hm' : L.y i/r ≤ L.y i/4 :=
    div_le_div_of_nonneg_left (L.yn i) (by norm_num) hr'
  refine build D hb ha hn hh hy hz (by linarith [add_one_le_exp (L.y i)]) hl
    (hq.trans (exp_le_exp.mpr hm')) ?_ P
  have hu := mul_le_mul_of_nonneg_right (show 2 ≤ exp (L.z i) by
    linarith [add_one_le_exp (L.z i),L.pos i]) (exp_pos (L.z i)).le
  rw [← exp_add] at hu
  exact hu.trans (exp_le_exp.mpr (by linarith))

end LambertVariation.Ladder
