module

public import FormPrimes.Power.Residual

@[expose] public section
noncomputable section
namespace PowerClasses.Sieve
open Finset Real Filter
open scoped Classical Topology

variable {a : ℕ → ℤ} {C H b J G m : ℕ} {ε Z t X : ℝ}

def light (a : ℕ → ℤ) (D : ℝ) (d : ℕ) := support a d ∧ (d.divisors.card:ℝ) ≤ D

def ceiling (H J : ℕ) := topBound H * ((J:ℝ)+1)^161

theorem fewer {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) : d.divisors.card ≤ n.divisors.card :=
  card_le_card fun _ hv => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hv).1.trans hd,hn.ne'⟩

theorem Route.prediction (U : Route) (ha : ∀ d, |a d| ≤ C) (hb : 2 ≤ b)
    (hw : AllWhole b (contribution a))
    (hH : 0 < H) (hd : ∀ j, U.d j ≤ H*(j+1)^3)
    (hJ : fee C H * price 161 - ∑ i ∈ range U.J, bill C H i < ε)
    (hx : exp (100000*U.t) ≤ X)
    (hc : U.J*((hits (light a (ceiling H U.J)) X).card*(5*exp (-U.cutoff))) ≤ 1/8) :
    close a b U.d U.J ε := by
  obtain ⟨n,hn,he,hv⟩ := U.choose _ hc
  obtain ⟨k,hk⟩ := hw n
  have hit (j : ℕ) (hj : j ∈ Icc 1 U.J) :
      contribution a (U.d j) = contribution a (n+j) := by
    have hl := (mem_Icc.mp hj).1
    have hu := (mem_Icc.mp hj).2
    apply sum_subset
    · intro e h
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h).1.trans (U.fixed hn hu),by omega⟩
    intro e hd' h
    by_contra h0
    apply h
    refine Nat.mem_divisors.mpr ⟨hv _ hj _ (mem_hits.mpr ⟨Nat.pos_of_mem_divisors hd',
      ?_,h0,?_⟩) (Nat.mem_divisors.mp hd').1,(U.pos _).ne'⟩
    · have h1 : n < length U.t := (U.draw.mem.mp hn).1
      have h2 := U.depth
      have h3 := Nat.le_of_dvd (show 0 < n+j by omega) (Nat.mem_divisors.mp hd').1
      exact le_trans (by exact_mod_cast (by omega : e ≤ 4*length U.t))
        ((length_ub U.ht).trans hx)
    have ho := fewer (Nat.mem_divisors.mp hd').1 (by omega)
    refine le_trans (by exact_mod_cast ho : (e.divisors.card:ℝ) ≤ ((n+j).divisors.card:ℝ))
      ((U.bound hn he hH hd hl).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by gcongr) _)
      (by unfold topBound; positivity)
  have eq : preview a b U.d U.J =
      ∑ i ∈ range U.J, (contribution a (n+(i+1)):ℝ)/(b:ℝ)^(i+1) := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [readDigit,hit (i+1) (mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩)]
  refine ⟨k,?_⟩
  rw [eq]
  exact (residual hk (pays C H) U.J (fun i _ =>
    pay ha hb i (U.bound hn he hH hd (by omega)))).trans_lt hJ

theorem compare (ha : ∀ d, |a d| ≤ C) (hb : 2 ≤ b) (hw : AllWhole b (contribution a))
    (hH : 0 < H) (hj : 1 ≤ J) (hJ : fee C H * price 161 - ∑ i ∈ range J, bill C H i < ε)
    (ht : 1 ≤ t) (hW : (modulus G:ℝ) ≤ exp t) (hl : J ≤ length t)
    (hG : 2*J ≤ G) (hfit : H*(J+1)^3 ≤ G)
    (hc : J*((hits (light a (ceiling H J)) X).card*(5*exp (-(t/(J:ℝ)^2)))) ≤ 1/8)
    (hx : exp (100000*t) ≤ X) {d : ℕ → ℕ} {s : ℕ}
    (hd : ∀ j, 0 < d j) (hf : ∀ j, d j ≤ H*(j+1)^3)
    (hs : Tracks (modulus G) s d) : close a b d J ε := by
  let U : Route := ⟨d,J,G,s,t,hj,ht,hW,hl,hG,hd,fun j h => (hf j).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)).trans hfit),hs⟩
  exact U.prediction ha hb hw hH hf hJ hx hc

theorem no_lift (r : Record a) (J : ℕ) : r.Good 0 J := by
  intro s _ _
  have hv : 0 < r.lift 0 + s := Nat.add_pos_left (r.lift_pos _) _
  refine (part_le hv).trans ?_
  have hh : r.lift 0 ≤ r.P := by simp only [Record.lift,mul_zero,add_zero]; have := r.midpoint; omega
  have h1 := r.P_pos
  have h2 := le_self_pow₀ (by omega : 1 ≤ s+1) (by decide : 2 ≠ 0)
  apply le_trans _ (Nat.mul_le_mul_left (8*r.P) h2)
  nlinarith

end PowerClasses.Sieve
