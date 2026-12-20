module
public import FixedShifts.Envelope
public import FixedShifts.Places

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Filter Finset Topology

namespace Trial
variable {x : ℝ} (R : Trial x)

theorem npos : 0 < R.n := by have := R.early; omega
theorem upos : 0 < R.u := (R.F.block R.start).positive

theorem room : R.n * 2^R.k * 2^R.k ≤ R.u := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ R.hi.le)).trans
    (le_trans ?_ (R.F.block R.start).low)
  change _ ≤ (2^(R.i+R.k))^4
  rw [← pow_mul,← pow_add,← pow_add]
  have := R.kl
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem top : R.u ≤ R.n * 2^(4*R.k+4) := by
  refine (R.F.block R.start).high.le.trans ?_
  have he : (R.i + R.k + 1)*4=4*R.i+(4*R.k+4) := by omega
  rw [limit_eq,he,pow_add]
  exact Nat.mul_le_mul_right _ R.lo

def Q : ℝ := (R.u:ℝ) / (R.n * (2:ℝ)^R.k)
def step (v : ℝ) := ⌊R.Q / v⌋₊
def pitch (v : ℝ) := 2^R.k * R.step v
def origin (v : ℝ) := (R.u:ℝ) / R.pitch v
def point (v z : ℝ) := ⌊z/v * R.origin v⌋₊

theorem Q_large : 2^R.k ≤ R.Q := by
  have hp := R.npos
  rw [Q,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast R.room

theorem Q_pos : 0 < R.Q := lt_of_lt_of_le (by positivity) R.Q_large

theorem width_room {v : ℝ} (hv : 1 < v) {a : ℕ} (ha : 4 ≤ R.k) (hb : a ≤ 2^(R.k-4)) :
    R.pitch v * a ≤ width R.k := by
  have hp := R.npos
  have h₁ : R.n * R.pitch v ≤ R.u := by
    have h : (R.step v:ℝ) ≤ R.Q := (Nat.floor_le
      (div_nonneg R.Q_pos.le (by linarith : 0 ≤ v))).trans
      (div_le_self R.Q_pos.le hv.le)
    rw [Q,le_div_iff₀ (by positivity),mul_comm,mul_assoc] at h
    unfold pitch
    exact_mod_cast h
  have hl := (Nat.le_of_mul_le_mul_left (h₁.trans R.top) hp)
  refine (Nat.mul_le_mul hl hb).trans ?_
  rw [← pow_add,width,show 4*R.k+4+(R.k-4)=5*R.k by omega]

theorem pitch_pos {v : ℝ} (hv : 1 < v) (ht : v < 2) : 0 < R.pitch v := by
  have h : 2 ≤ R.Q := (large (R.k-1)).trans
    (by rw [Nat.sub_add_cancel (show 1 ≤ R.k by have := R.kl; omega)]; exact R.Q_large)
  exact Nat.mul_pos (by positivity) (Nat.floor_pos.mpr ((le_div_iff₀
    (by linarith : 0 < v)).mpr (by linarith)))

theorem align {v z : ℝ} (hv : 1 < v) (ht : v < 2) (a l : ℕ)
    (hz : z = 2^l*v/(↑a+1)) (hl : l ≤ R.k) (ha : a+1 ≤ 2^(R.k-4))
    {p : ℕ} (hp : p ∈ Icc 1 (2*size R.k)) :
    (↑(R.point v z):ℝ) = z/v * R.origin v ∧ p ∣ R.point v z ∧
    ∃ t ∈ Icc 1 (width R.k), R.u = t * R.point v z := by
  have h := R.pitch_pos hv ht
  let t := (R.pitch v * (a+1))/2^l
  have he : t*2^l = R.pitch v * (a+1) := Nat.div_mul_cancel
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 hl) _) _)
  have htp : 0 < t := Nat.pos_of_mul_pos_right
    (he.symm ▸ Nat.mul_pos h (Nat.succ_pos a) : 0 < t * 2^l)
  have ht' : t ∈ Icc 1 (width R.k) := mem_Icc.mpr ⟨htp,
    (Nat.div_le_self _ _).trans (R.width_room hv (by have := R.kl; omega) ha)⟩
  have hm : t*p ∣ R.u := multiple_test (R.F.block R.start) ht' hp
  have hu := Nat.mul_div_cancel' ((dvd_mul_right t p).trans hm)
  have hc : (↑(R.u/t):ℝ) = z/v * R.origin v := by
    have hv' : 0 < v := by linarith
    have he' : (t:ℝ)*2^l = R.pitch v * ((a:ℝ)+1) := by exact_mod_cast he
    have hu' : (t:ℝ)*↑(R.u/t) = R.u := by exact_mod_cast hu
    rw [hz,origin]
    field_simp
    linear_combination (↑(R.u/t):ℝ)*(-he') + 2^l*hu'
  have hy : R.point v z = R.u/t := by rw [point,← hc,Nat.floor_natCast]
  rw [hy]
  exact ⟨hc,Nat.dvd_of_mul_dvd_mul_left htp (by rwa [hu]),t,ht',hu.symm⟩
end Trial

end FixedShifts.Screen
