module

public import FormPrimes.Power.Moments

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open DirichletCharacter

def tonesAt (m : ℕ) := if h : m ≠ 0 then
  letI : NeZero m := ⟨h⟩
  (univ : Finset (DC m)).image Tone.reduce
  else ∅

def pool (F : ℝ) := (Icc 1 ⌊F⌋₊).biUnion tonesAt

theorem in_pool {x : Tone} {F : ℝ} (hF : 0 ≤ F) : x ∈ pool F ↔ (x.level:ℝ) ≤ F := by
  constructor
  · intro h
    obtain ⟨m,hm,hm'⟩ := mem_biUnion.mp h
    obtain ⟨h0,hu⟩ := mem_Icc.mp hm
    have hn : m ≠ 0 := Nat.ne_of_gt h0
    have : NeZero m := ⟨hn⟩
    rw [tonesAt,dite_eq_left hn] at hm'
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hm'
    apply (Nat.le_floor_iff hF).mp
    exact (Nat.le_of_dvd h0 (conductor_dvd_level χ)).trans hu
  intro h
  refine mem_biUnion.mpr ⟨x.level,mem_Icc.mpr ⟨x.pos,Nat.le_floor h⟩,?_⟩
  have : NeZero x.level := ⟨x.pos.ne'⟩
  rw [tonesAt,dite_eq_left x.pos.ne']
  exact mem_image.mpr ⟨x.lift dvd_rfl,mem_univ _,Tone.reduce_lift x dvd_rfl⟩

def loud (P : Finset ℕ) (Z ρ : ℝ) (G j : ℕ) :=
  (pool (Z^(G*j))).filter fun x => ρ < bias P x

variable {P : Finset ℕ} {Z ρ B C : ℝ} {G j s : ℕ}

theorem LargeSieve.population (H : LargeSieve C) (hc : 1 ≤ C)
    (hP : P.Nonempty) (hp : P ⊆ window Z) (hz : 1 < Z)
    (hr : 0 < ρ) (hj : j ∈ Icc 1 s)
    (hB : 2*C * (2*Z*(2*G*s)/P.card)^(2*G) ≤ B/4 * ρ^(2*(2*G))) :
    ((loud P Z ρ G j).card:ℝ) ≤ (B/4)^j := by
  let I := loud P Z ρ G j
  let k := 2*G*j
  have hz' : 0 < Z := by linarith
  have hc' : 0 < C := by linarith
  have he : (Z^(G*j))^2 ≤ (2*Z)^k := by
    rw [← pow_mul,show G*j*2 = k by unfold k; ring]
    exact pow_le_pow_left₀ hz'.le (by linarith) _
  have hh := H.moment hc'.le hP hp hz (one_le_pow₀ hz.le)
    (I:=I) (fun _ h => (in_pool (by positivity)).mp (mem_filter.mp h).1) he le_rfl
  have hb : (I.card:ℝ) * ρ^(2*k) ≤ ∑ x ∈ I, bias P x ^ (2*k) := by
    simpa using sum_le_sum (s:=I) (fun x h =>
      pow_le_pow_left₀ hr.le (mem_filter.mp h).2.le (2*k))
  have hjs : (j:ℝ) ≤ s := by exact_mod_cast (mem_Icc.mp hj).2
  have hj1 := (mem_Icc.mp hj).1
  have hd : 2*Z*k/P.card ≤ 2*Z*(2*G*s)/P.card := by
    unfold k
    push_cast
    gcongr
  refine le_of_mul_le_mul_right ((hb.trans hh).trans ?_) (pow_pos hr _)
  have ht := pow_le_pow_left₀ (show 0 ≤ 2*C * (2*Z*(2*G*s)/P.card)^(2*G) by positivity) hB j
  rw [mul_pow,mul_pow (B/4),← pow_mul,← pow_mul,show 2*(2*G)*j = 2*k by unfold k; ring] at ht
  exact le_trans (mul_le_mul
    (le_self_pow₀ (by linarith : 1 ≤ 2*C) (by omega : j ≠ 0))
    (pow_le_pow_left₀ (by positivity) hd k) (by positivity) (by positivity)) ht

end PowerClasses
