module

public import SignedPairs.Scarce

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset


open PrimeWords

def ray (f : ℕ → ℤ) (c p : ℕ) := f p + cross f p c

variable {r N c C b : ℕ} {f : ℕ → ℤ} {a : ℤ}

theorem Nice.cop {S : Finset ℕ} (hi : Nice c S) (hc : 0 < c) :
    c.Coprime (∏ q ∈ S, q) := by
  obtain ⟨hs,he⟩ := hi.prod
  rw [← Nat.disjoint_primeFactors hc.ne' hs.1.ne',he]
  exact disjoint_left.mpr fun p hp hq =>
    (hi p hq).2.not_ge (Nat.le_of_dvd hc (Nat.mem_primeFactors.mp hp).2.1)

theorem sum_ray (hf : Supported f) (hc : 0 < c) (S : Finset ℕ) (hi : Nice c S)
    (ha : Apart f S) (he : ∀ p ∈ S, ray f c p = a) :
    Gain f c (∏ p ∈ S, p) = #S*a := by
  induction S using Finset.induction_on with
  | empty => simp [Gain]
  | @insert p T hp ih =>
    have sub : T ⊆ insert p T := subset_insert ..
    have ht : Nice c T := fun q hq => hi q (sub hq)
    have ha' : Apart f T := fun q hq t ht => ha q (sub hq) t (sub ht)
    have ih' := ih ht ha' (fun q hq => he q (sub hq))
    let m := ∏ q ∈ T, q
    obtain ⟨hm,hm'⟩ : Beyond c m ∧ m.primeFactors = T := ht.prod
    obtain ⟨pp,pc⟩ := hi p (mem_insert_self ..)
    have cp : p.Coprime (c*m) := by
      rw [← Nat.disjoint_primeFactors pp.ne_zero (mul_pos hc hm.1).ne',
        Nat.primeFactors_mul hc.ne' hm.1.ne',pp.primeFactors,hm',disjoint_singleton_left,
        mem_union]
      exact fun h => h.elim (fun h => pc.not_ge
        (Nat.le_of_dvd hc (Nat.mem_primeFactors.mp h).2.1)) hp
    have hz : cross f p m = 0 := by
      rw [cross,pp.primeFactors,hm',sum_singleton]
      exact sum_eq_zero fun q hq => ha p (mem_insert_self ..) q (sub hq)
        (fun e => hp (e.symm ▸ hq))
    have val : contribution f p = f p := by
      rw [contribution,pp.divisors,sum_pair pp.ne_one.symm,hf.unit,zero_add]
    have h := he p (mem_insert_self ..)
    unfold ray at h
    rw [prod_insert hp,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      ← ih',Gain,Gain,mul_left_comm,hf.product pp.pos (mul_pos hc hm.1) cp,
      cross_split f (ht.cop hc) hc hm.1,hz,val]
    unfold m
    omega

def Rays (f : ℕ → ℤ) (c : ℕ) := {p : ℕ | p.Prime ∧ ray f c p ≠ 0}

theorem ray_constant (hw : Bounded f C) (hc' : #c.primeFactors ≤ 1)
    (hr : (Rays f c).Infinite) :
    ∃ a : ℤ, a ≠ 0 ∧ {p : ℕ | p.Prime ∧ ray f c p = a}.Infinite := by
  have aux (p) (hp : p ∈ Rays f c) : ray f c p ∈ Set.Icc (-(2*C : ℤ)) (2*C) := by
    have hx : |cross f p c| ≤ C := by
      rw [cross,hp.1.primeFactors,sum_singleton]
      apply (norm_sum _ _ (fun q _ => hw (p*q))).trans
      exact_mod_cast (Nat.mul_le_mul_right C hc').trans (Nat.one_mul C).le
    have h1 := abs_le.mp hx
    have h2 := abs_le.mp (hw p)
    rw [Set.mem_Icc,ray]
    omega
  obtain ⟨a,_,ha⟩ := infinite_class hr (Set.finite_Icc _ _) (ray f c) aux
  obtain ⟨p,hp,h⟩ := ha.nonempty
  refine ⟨a,h ▸ hp.2,?_⟩
  intro ht
  apply ha
  apply ht.subset
  intro q hq
  exact ⟨hq.1.1,hq.2⟩


theorem Scarce.stars (h : Scarce f r N) (hf : Supported f) (hw : Bounded f C)
    (hc : 0 < c) (hc' : #c.primeFactors ≤ 1)
    (hne : a ≠ 0) (hi : {p : ℕ | p.Prime ∧ ray f c p = a}.Infinite) :
    Supply f (C + (1+r)*C + a.natAbs) c 1 := by
  intro t _
  refine ⟨t,fun K => ?_⟩
  let V := {p : ℕ | p.Prime ∧ ray f c p = a} \ Set.Iic (N+K+c)
  have hv : V.Infinite := hi.sdiff (Set.finite_Iic _)
  have large (p) (hp : p ∈ V) : N+K+c < p := lt_of_not_ge hp.2
  obtain ⟨S,hs,he,ha⟩ := h.apart hv (fun p hp => ⟨hp.1.1,by have := large p hp; omega⟩) t
  have nice (k) (hk : k ≤ N+K+c) : Nice k S := fun p hp =>
    ⟨(hs hp).1.1, hk.trans_lt (large p (hs hp))⟩
  let M := ∏ p ∈ S, p
  obtain ⟨hm,hm'⟩ : Beyond K M ∧ M.primeFactors = S := (nice K (by omega)).prod
  refine ⟨M,hm,by rw [hm',he],?_⟩
  have gain : |Gain f c M| = t*|a| := by
    rw [sum_ray hf hc S (nice c (by omega)) ha (fun p hp => (hs hp).1.2),
      he,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  rw [gain,pow_one]
  refine ⟨?_,?_,h.mild (by rw [hm']; exact nice N (by omega)) hc hc' hm.1 hw ?_⟩
  · have hl : 1 ≤ |a| := by have := abs_pos.mpr hne; omega
    have := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg t)
    omega
  · rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.le_add_left ..
  simp only [Nat.sub_self,pow_zero,mul_one]
  omega

theorem finite_rays (hb : 2 ≤ b) (hf : Supported f) (hw : Bounded f C)
    (hall : AllWhole b (contribution f)) (hc : 0 < c) (hc' : #c.primeFactors ≤ 1) :
    (Rays f c).Finite := by
  by_cases hp : Plenty f
  · exact (obstruction hb hf (hw.enlarge (show C ≤ 9*C by omega)) (by decide : 0 < 1)
      (by simp) (by decide : 0 < 2) (hp.stock hf hw) hall).elim
  unfold Plenty at hp
  push Not at hp
  obtain ⟨r,N,h⟩ := hp
  have hs : Scarce f r N := h
  by_contra hi
  obtain ⟨a,hne,ha⟩ := ray_constant hw hc' hi
  exact obstruction hb hf (hw.enlarge (by omega : C ≤ C + (1+r)*C + a.natAbs))
    hc hc' (by decide : 0 < 1) (hs.stars hf hw hc hc' hne ha) hall

end SignedPairs
