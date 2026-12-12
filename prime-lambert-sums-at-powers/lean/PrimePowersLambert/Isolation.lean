module

public import PrimePowersLambert.Selection

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset Filter

theorem approximate_integer (D b p k : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hb : 2 ≤ b) (hs : Summable (cost c)) (hp : p.Prime) (hD : D < p)
    (h₀ : 2^20 ≤ p.sqrt) (hk : k ≤ p)
    (h : whole (tail (b:ℝ)⁻¹ c 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, D ∣ n ∧ p ∣ n+k ∧ ∃ z : ℤ,
      |(z:ℝ) - (component (b:ℝ)⁻¹ c n p - component (b:ℝ)⁻¹ c 0 p)| ≤ ε := by
  let r := (b:ℝ)⁻¹
  obtain ⟨hr,hr',hbr⟩ := base b hb
  have hJ := hc.2.1
  obtain ⟨Z,hZ,hg⟩ := prescription _ _ _ _ _ _ hc hb hs hp hD h₀ hk (ε/2/J) (by positivity)
  obtain ⟨n,hd,hn,hn',he⟩ := hg k le_rfl
  obtain ⟨m,hd',hm,hm',he'⟩ := hg 0 (Nat.zero_le _)
  obtain ⟨x,hx⟩ := propagate _ _ _ _ _ hc hr (by linarith) hbr h n
  obtain ⟨y,hy⟩ := propagate _ _ _ _ _ hc hr (by linarith) hbr h m
  refine ⟨n,hd,hn,x-y,?_⟩
  have heq : (∑ q ∈ range Z, component r c n q) - (∑ q ∈ range Z, component r c m q) =
      component r c n p - component r c 0 p := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem p (mem_range.mpr hZ)]
    · rw [component_period D r J c hc m p hd' (by simpa using hm)]
    intro q hq hne
    by_cases hv : Nat.Prime q
    · rw [component_period D r J c hc n q hd (hn' q (mem_range.mp hq) hv hne),
        component_period D r J c hc m q hd' (hm' q (mem_range.mp hq) hv hne),sub_self]
    rw [absent c _ n q (fun ha => hv ha.1),absent c _ m q (fun ha => hv ha.1),sub_self]
  have hdv : J*(ε/2/J) = ε/2 := by field_simp
  rw [hdv] at he he'
  rw [Int.cast_sub,← hx,← hy,← heq]
  rw [abs_le] at he he' ⊢
  unfold r
  constructor <;> linarith

theorem gap (z : ℤ) (x ε : ℝ) (hε : 0 < ε) (hl : 4*ε ≤ |x|) (hu : |x| ≤ 1/4)
    (he : |(z:ℝ)-x| ≤ 3*ε) : False := by
  by_cases hz : z=0
  · rw [hz,Int.cast_zero,zero_sub,abs_neg] at he;linarith
  have ht : 1 ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hh := abs_add_le ((z:ℝ)-x) x
  rw [sub_add_cancel] at hh
  linarith

theorem separated (D : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r < 1) (hi : {p | active c p}.Infinite) :
    ∃ p k : ℕ, active c p ∧ D < p ∧ 2^20 ≤ p.sqrt ∧ 0 < k ∧ k < p ∧
      ∃ ε : ℝ, 0 < ε ∧ J*r^p*(1-r)⁻¹ ≤ ε ∧
        4*ε ≤ |(c p k:ℝ)*r^k| ∧ |(c p k:ℝ)*r^k| ≤ 1/4 := by
  have hd := hc.1
  have hJ := hc.2.1
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul J
  rw [mul_zero] at ht
  obtain ⟨T,hT⟩ := (ht.eventually_lt_const (by norm_num : (0:ℝ)<1/4)).exists
  let ε := r^(T+2*D)/4
  have hε : 0 < ε := by unfold ε;positivity
  have hs := ht.mul_const (1-r)⁻¹
  rw [zero_mul] at hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually_lt_const hε)
  obtain ⟨p,hp,hl⟩ := hi.exists_gt (N+T+2*D+2^20*2^20)
  change active c p at hp
  obtain ⟨j,hj⟩ := hp.2
  let k := j%D+D*(T/D+1)
  have hk : T < k := lt_of_lt_of_le (Nat.lt_mul_div_succ _ hd) (Nat.le_add_left ..)
  have hu : k ≤ T+2*D := by
    unfold k;rw [Nat.mul_succ]
    have := Nat.mul_div_le T D
    have := Nat.mod_lt j hd
    omega
  have hn : c p k ≠ 0 := by
    have hm : k ≡ j [MOD D] := by unfold Nat.ModEq k;rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
    rwa [hc.2.2.2 p k j hm]
  refine ⟨p,k,hp,by omega,Nat.le_sqrt.mpr (by omega),by omega,by omega,ε,hε,
    (hN p (by omega)).le,?_⟩
  rw [abs_mul,abs_of_pos (pow_pos hr _)]
  constructor
  · have hh : 1 ≤ |(c p k:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    unfold ε;rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact (pow_le_pow_of_le_one hr.le hr'.le hu).trans (le_mul_of_one_le_left (by positivity) hh)
  exact (mul_le_mul (hc.2.2.1 p k) (pow_le_pow_of_le_one hr.le hr'.le hk.le)
    (by positivity) hJ.le).trans hT.le

end PrimePowersLambert
