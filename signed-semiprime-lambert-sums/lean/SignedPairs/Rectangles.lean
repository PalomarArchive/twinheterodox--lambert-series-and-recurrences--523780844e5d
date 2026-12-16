module

public import SignedPairs.Obstruction

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset


open PrimeWords

theorem infinite_class {α β : Type} {s : Set α} {v : Set β} (hs : s.Infinite)
    (hv : v.Finite) (g : α → β) (hg : ∀ a ∈ s, g a ∈ v) :
    ∃ b ∈ v, {a ∈ s | g a = b}.Infinite := by
  by_contra! h
  exact hs ((hv.biUnion (t := fun b => {a ∈ s | g a = b}) h).subset
    (fun a ha => Set.mem_biUnion (hg a ha) ⟨ha,rfl⟩))

def Nice (N : ℕ) (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p ∧ N < p

def common (f : ℕ → ℤ) (S : Finset ℕ) :=
  {q : ℕ | q.Prime ∧ ∀ p ∈ S, f (p*q) ≠ 0}

def Plenty (f : ℕ → ℤ) :=
  ∀ r N, ∃ S, Nice N S ∧ #S = r ∧ (common f S).Infinite

variable {f : ℕ → ℤ} {N t : ℕ} {S T : Finset ℕ}

theorem Nice.prod (hs : Nice N S) :
    Beyond N (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  have he := Nat.primeFactors_prod (s:=S) (fun p hp => (hs p hp).1)
  exact ⟨⟨prod_pos (fun p hp => (hs p hp).1.pos), by
    rw [he]
    exact fun p hp => (hs p hp).2⟩,he⟩

theorem Plenty.rect (hh : Plenty f) (t N : ℕ) :
    ∃ S T, Nice N S ∧ Nice N T ∧ Disjoint S T ∧ #S = t ∧ #T = t ∧
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ p ∈ S, ∀ q ∈ T, 1 ≤ e*f (p*q) := by
  classical
  obtain ⟨U,hU,hu,h⟩ := hh (2*t) N
  let g := fun q : ℕ => fun p : ↥U => decide (0 < f (p.val*q))
  obtain ⟨v,_,hv⟩ := infinite_class h (Set.finite_univ (α:=↥U → Bool)) g
    (fun _ _ => Set.mem_univ _)
  obtain ⟨T,hT,hct⟩ := (hv.sdiff (U.finite_toSet.union (Set.finite_Iic N))).exists_subset_card_eq t
  have edge (p) (hp : p ∈ U) (q) (hq : q ∈ T) :
      f (p*q) ≠ 0 ∧ (0 < f (p*q) ↔ v ⟨p,hp⟩ = true) := by
    obtain ⟨⟨⟨_,hn⟩,he⟩,_⟩ := hT hq
    exact ⟨hn p hp,by rw [← he]; simp [g]⟩
  have nt : Nice N T := fun q hq => ⟨(hT hq).1.1.1,lt_of_not_ge (fun hq' =>
    (hT hq).2 (Or.inr hq'))⟩
  have dj : Disjoint U T := disjoint_left.mpr fun _ hp hq => (hT hq).2 (Or.inl hp)
  let yes := fun p => ∃ hp : p ∈ U, v ⟨p,hp⟩ = true
  have hcard := card_filter_add_card_filter_not (s:=U) yes
  by_cases h₁ : t ≤ #(U.filter yes)
  · obtain ⟨S,hs,he⟩ := exists_subset_card_eq h₁
    have sub := hs.trans (filter_subset _ _)
    refine ⟨S,T,fun p hp => hU p (sub hp),nt,disjoint_of_subset_left sub dj,he,hct,
      1,Or.inl rfl,fun p hp q hq => ?_⟩
    obtain ⟨hpu,hhp⟩ := (mem_filter.mp (hs hp)).2
    have := (edge p hpu q hq).2.mpr hhp
    omega
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq
    (show t ≤ #(U.filter (fun p => ¬yes p)) by omega)
  have sub := hs.trans (filter_subset _ _)
  refine ⟨S,T,fun p hp => hU p (sub hp),nt,disjoint_of_subset_left sub dj,he,hct,
    -1,Or.inr rfl,fun p hp q hq => ?_⟩
  obtain ⟨hn,hiff⟩ := edge p (sub hp) q hq
  have hle : ¬ 0 < f (p*q) := fun hh' =>
    (mem_filter.mp (hs hp)).2 ⟨sub hp,hiff.mp hh'⟩
  omega


theorem Plenty.big (hh : Plenty f) (hf : Supported f) (t N : ℕ) :
    ∃ M, Beyond N M ∧ #M.primeFactors ≤ 2*t ∧ (t:ℤ)^2 ≤ 3*|contribution f M| := by
  obtain ⟨S,T,hS,hT,hd,hs,ht,e,he,hedge⟩ := hh.rect t N
  let x := ∏ p ∈ S, p
  let y := ∏ p ∈ T, p
  obtain ⟨bx,px⟩ : Beyond N x ∧ x.primeFactors = S := hS.prod
  obtain ⟨by',py⟩ : Beyond N y ∧ y.primeFactors = T := hT.prod
  have hc : x.Coprime y := (Nat.disjoint_primeFactors bx.1.ne' by'.1.ne').mp
    (by rw [px,py]; exact hd)
  have hig : (t:ℤ)^2 ≤ e*cross f x y := by
    unfold cross
    rw [px,py,mul_sum]
    simp_rw [mul_sum]
    calc
      _ = ∑ _p ∈ S, ∑ _q ∈ T, (1 : ℤ) := by simp [ht,hs,pow_two]
      _ ≤ _ := sum_le_sum (fun p hp => sum_le_sum (hedge p hp))
  have cj := hf.product bx.1 by'.1 hc
  have px' : #x.primeFactors = t := by rw [px,hs]
  have py' : #y.primeFactors = t := by rw [py,ht]
  by_cases a : (t:ℤ)^2 ≤ 3*|contribution f x|
  · exact ⟨x,bx,by omega,a⟩
  by_cases b : (t:ℤ)^2 ≤ 3*|contribution f y|
  · exact ⟨y,by',by omega,b⟩
  have pm := Nat.primeFactors_mul bx.1.ne' by'.1.ne'
  refine ⟨x*y,⟨mul_pos bx.1 by'.1,fun p hp => ?_⟩,?_,?_⟩
  · rw [pm,mem_union] at hp
    exact hp.elim (bx.2 p) (by'.2 p)
  · rw [pm]
    exact (card_union_le ..).trans (by omega)
  have aa (z : ℤ) : -|z| ≤ z ∧ z ≤ |z| := ⟨neg_abs_le z,le_abs_self z⟩
  have xh := aa (contribution f x)
  have yh := aa (contribution f y)
  have mh := aa (contribution f (x*y))
  rcases he with rfl|rfl <;> omega

theorem Bounded.enlarge {C D : ℕ} (hc : Bounded f C) (hd : C ≤ D) : Bounded f D :=
  fun n => (hc n).trans (by exact_mod_cast hd)

theorem Plenty.stock {C : ℕ} (hh : Plenty f) (hf : Supported f) (hc : Bounded f C) :
    Supply f (9*C) 1 2 := by
  intro t ht
  refine ⟨2*t,fun N => ?_⟩
  obtain ⟨M,bm,pm,hig⟩ := hh.big hf t N
  have ge : Gain f 1 M = contribution f M := by simp [Gain,contribution,hf.unit]
  refine ⟨M,bm,pm,by rw [ge]; exact hig,?_,0,?_⟩
  · rw [ge]
    apply (hf.bound hc M).trans
    have hh' : #M.primeFactors+1 ≤ 3*t := by omega
    exact_mod_cast (show (#M.primeFactors+1)^2*C ≤ 9*C*t^2 from
      calc
        _ ≤ (3*t)^2*C := by gcongr
        _ = _ := by ring)
  rw [one_mul]
  apply mild_of_size hc
  simp only [Nat.reduceSub,pow_one]
  exact (Nat.mul_le_mul_right C pm).trans (by nlinarith)

end SignedPairs
