module

public import DisjointPrimes.Restrict

@[expose] public section
noncomputable section
namespace DisjointPrimes
open PrimeClasses Finset
open scoped Classical

/-- In one class take the smaller prime first. Across classes use the given class order. -/
def pairs (C : Bool → Set ℕ) (a b : Bool) : Set (ℕ × ℕ) :=
  {t | t.1 ∈ C a ∧ t.2 ∈ C b ∧ (a = b → t.1 < t.2)}

def pattern (a b i : Bool) : ℕ := (if a = i then 1 else 0) + (if b = i then 1 else 0)

variable {C : Bool → Set ℕ} {a b : Bool}

theorem distinct (sep : separated C) {p q : ℕ} (h : (p,q) ∈ pairs C a b) : p ≠ q := by
  rintro rfl
  exact (lt_irrefl p) (h.2.2 (sep a b p h.1 h.2.1))

theorem maps (sep : separated C) (hp : primesOnly C) (a b : Bool) :
    Set.MapsTo (fun t => t.1*t.2) (pairs C a b) {n | layer C (pattern a b) n} := by
  rintro ⟨p,q⟩ h
  have pp := hp a p h.1
  have pq := hp b q h.2.1
  have hn : p ≠ q := distinct sep h
  have hf : (p*q).primeFactors = {p,q} := by
    rw [Nat.primeFactors_mul pp.ne_zero pq.ne_zero,pp.primeFactors,pq.primeFactors]
    simp
  change layer C (pattern a b) (p*q)
  refine ⟨(Nat.squarefree_mul ((Nat.coprime_primes pp pq).mpr hn)).mpr
    ⟨pp.prime.squarefree,pq.prime.squarefree⟩,?_,?_⟩
  · intro r hr
    rw [hf,mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨a,h.1⟩
    · exact ⟨b,h.2.1⟩
  funext i
  have hpi : p ∈ C i ↔ a = i := ⟨sep a i p h.1,fun e => e ▸ h.1⟩
  have hqi : q ∈ C i ↔ b = i := ⟨sep b i q h.2.1,fun e => e ▸ h.2.1⟩
  simp only [counts,factors,hf,pattern,filter_insert,filter_singleton,hpi,hqi]
  split_ifs <;> simp [hn]

theorem inject (sep : separated C) (hp : primesOnly C) (a b : Bool) :
    Set.InjOn (fun t => t.1*t.2) (pairs C a b) := by
  rintro ⟨p,q⟩ h ⟨r,s⟩ h' he
  change p*q = r*s at he
  have pp := hp a p h.1
  have pr := hp a r h'.1
  have pq := hp b q h.2.1
  have ps := hp b s h'.2.1
  have hdiv : p ∣ r*s := he ▸ dvd_mul_right p q
  rcases pp.dvd_mul.mp hdiv with hpr | hps
  · have er := (Nat.prime_dvd_prime_iff_eq pp pr).mp hpr
    subst r
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pp.pos he)
  have es := (Nat.prime_dvd_prime_iff_eq pp ps).mp hps
  subst s
  rw [Nat.mul_comm r] at he
  have eq := Nat.eq_of_mul_eq_mul_left pp.pos he
  have e := sep a b p h.1 h'.2.1
  have l : p < q := h.2.2 e
  have m : r < p := h'.2.2 e
  omega

theorem onto (sep : separated C) (a b : Bool) :
    Set.SurjOn (fun t => t.1*t.2) (pairs C a b) {n | layer C (pattern a b) n} := by
  intro n hn
  change layer C (pattern a b) n at hn
  have he := (rebuild hn).symm
  unfold assemble at he
  have hc : ∀ i, (factors C n i).card = pattern a b i := fun i => congrFun hn.2.2 i
  by_cases e : a=b
  · subst b
    obtain ⟨p,q,hnq,hf⟩ := card_eq_two.mp (show (factors C n a).card = 2 by simp [hc,pattern])
    have hz : factors C n (!a) = ∅ := card_eq_zero.mp (by cases a <;> simp [hc,pattern])
    have hu : (univ : Finset Bool) = {a,!a} := by cases a <;> decide
    rw [hu,biUnion_insert,singleton_biUnion,hz,union_empty,hf,prod_pair hnq] at he
    have hp : p ∈ C a := (mem_filter.mp (show p ∈ factors C n a by simp [hf])).2
    have hq : q ∈ C a := (mem_filter.mp (show q ∈ factors C n a by simp [hf])).2
    rcases hnq.lt_or_gt with h | h
    · exact ⟨(p,q),⟨hp,hq,fun _ => h⟩,he.symm⟩
    · exact ⟨(q,p),⟨hq,hp,fun _ => h⟩,(Nat.mul_comm q p).trans he.symm⟩
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (factors C n a).card = 1 by simp [hc,pattern,Ne.symm e])
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (factors C n b).card = 1 by simp [hc,pattern,e])
  have hpa : p ∈ C a := (mem_filter.mp (show p ∈ factors C n a by simp [hp])).2
  have hqb : q ∈ C b := (mem_filter.mp (show q ∈ factors C n b by simp [hq])).2
  have hnq : p ≠ q := by rintro rfl; exact e (sep _ _ _ hpa hqb)
  have hu : (univ : Finset Bool) = {a,b} := by cases a <;> cases b <;> first | decide | contradiction
  rw [hu,biUnion_insert,singleton_biUnion,hp,hq,singleton_union,prod_pair hnq] at he
  exact ⟨(p,q),⟨hpa,hqb,fun h => (e h).elim⟩,he.symm⟩

theorem pairIndex (sep : separated C) (hp : primesOnly C) (a b : Bool) :
    Set.BijOn (fun t => t.1*t.2) (pairs C a b) {n | layer C (pattern a b) n} :=
  ⟨maps sep hp a b,inject sep hp a b,onto sep a b⟩

theorem pairSum (sep : separated C) (hp : primesOnly C) (a b : Bool) :
    (∑' t : pairs C a b, 1/((2:ℝ)^(t.val.1*t.val.2)-1)) = products C 2 (pattern a b) := by
  let e := (pairIndex sep hp a b).equiv _
  have he := e.tsum_eq (fun n => 1/((2:ℝ)^n.val-1))
  refine he.trans ?_
  refine (_root_.tsum_subtype {n | layer C (pattern a b) n} (fun n => 1/((2:ℝ)^n-1))).trans ?_
  simp [products,Set.indicator]

end DisjointPrimes
