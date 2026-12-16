module

public import SignedPairs.Sample

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords PrimeWords.Screen
namespace Grid

variable {s K D L H : ℕ} (G : Grid s K D L H)
variable {G} {X c T J Y n k : ℕ} {M : Fin D → ℕ} {m : Fin D → Fin s → ℕ}


theorem Test.small_mod (b : G.Budget c X T J) (w : G.Test c X J Y M n m)
    (hk : K < k) (i j) :
    n+G.rho k i j ≡ c+(k-(K+1)) [MOD X.factorial] := by
  refine (((G.common k i j).of_dvd (Nat.factorial_dvd_factorial b.cap)).add_left n).trans ?_
  convert w.small.add_right (k-(K+1)) using 1
  omega

theorem Test.location (w : G.Test c X J Y M n m) (h : G.Place X M)
    (hk : K < k) (ht : k ≤ H) {i j l} {p : ℕ} (hp : p ∈ (m i j+k).primeFactors)
    (hd : p ∣ M l) : k = K+1 ∧ i = l ∧ j = G.A.r.c := by
  have hh := Nat.mem_primeFactors.mp hp
  have hb := (h.beyond l hh.1 hd).2.2
  obtain ⟨x,hr⟩ := w.rows
  have ha : p ∣ n + G.rho k i j := by
    rw [hr.eval₂];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hh.2.1 _) _
  have hc : p ∣ n+G.focus l :=
    ((w.signals l).dvd_iff (hd.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)))).mpr hd
  have he := ((Nat.modEq_zero_iff_dvd.mpr ha).trans
    (Nat.modEq_zero_iff_dvd.mpr hc).symm).add_left_cancel' _
  exact recover hk ht G.A.range (he.eq_of_lt_of_lt ((G.bound ht i j).trans_lt hb)
    ((G.bound G.A.range l G.A.r.c).trans_lt hb))

def principal (G : Grid s K D L H) k j := k = K+1 ∧ j = G.A.r.c

theorem Test.rest (b : G.Budget c X T J) (w : G.Test c X J Y M n m)
    (h : G.Place X M) (hc : ∀ i, #(M i).primeFactors ≤ T)
    (hk : K < k) {i j} (hn : ¬G.principal k j) :
    #(m i j+k).primeFactors ≤ 302*(J+c+k+1) := by
  let E := outside (G.modulus X M) (m i j+k)
  let Q := c + (k-(K+1))
  have hQ : 0 < Q := Nat.add_pos_left b.center _
  let R := G.stock ∪ univ.biUnion fun l => (M l).primeFactors
  let S := if k ≤ H then ∅ else R
  have hs : #S ≤ k := by
    unfold S
    split
    · simp
    · have hr : #R ≤ #G.stock+D*T :=
        (card_union_le ..).trans (Nat.add_le_add_left
          ((card_biUnion_le_card_mul _ _ _ (fun l _ => hc l)).trans (by simp)) _)
      exact hr.trans (b.stock.trans (by omega))
  have hu : (m i j+k).primeFactors ⊆ E ∪ Icc 1 Q ∪ S := by
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases hw : p ∣ G.modulus X M
    · obtain ⟨x,hr⟩ := w.rows
      have hs' : p ∈ R → p ∈ G.stock ∨ ∃ l, p ∣ M l := by
        intro hm
        rcases mem_union.mp hm with hm|hm
        · exact Or.inl hm
        obtain ⟨l,_,hy⟩ := mem_biUnion.mp hm
        exact Or.inr ⟨_,(Nat.mem_primeFactors.mp hy).2.1⟩
      have out (hm : p ∈ R) : p ∈ S := by
        unfold S
        split
        · next ht =>
          rcases hs' hm with ht'|⟨l,hl⟩
          · exact (hr.retained hk ht i j hp ht').elim
          have hl' := w.location h hk ht hp hl
          exact (hn ⟨hl'.1,hl'.2.2⟩).elim
        exact hm
      rcases pr.dvd_mul.mp hw with hv|hv
      · rcases pr.dvd_mul.mp hv with hh|hh
        · exact mem_union_right _ (out (mem_union_left _ ((G.root_iff pr).mp hh)))
        have hy : p ∣ n+G.rho k i j := by
          rw [hr.eval₂]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dv _) _
        have hy' : p ∣ Q := ((w.small_mod b hk i j).dvd_iff hh).mp hy
        exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨pr.pos,Nat.le_of_dvd hQ hy'⟩))
      obtain ⟨l,_,hl⟩ := from_prod pr hv
      exact mem_union_right _ (out (mem_union_right _ (mem_biUnion.mpr ⟨l,mem_univ _,
        Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_of_dvd_pow hl,(h.far l).1.ne'⟩⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hw⟩))
  have hE : #E ≤ 300*(J+k+1) := w.cost k (by omega) i j
  refine (card_le_card hu).trans ((card_union_le ..).trans
    ((Nat.add_le_add (card_union_le ..) hs).trans ?_))
  rw [Nat.card_Icc]
  unfold Q
  omega

end Grid

end SignedPairs
