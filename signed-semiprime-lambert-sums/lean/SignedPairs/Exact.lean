module

public import SignedPairs.Survive

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords PrimeWords.Screen
namespace Grid

variable {s K D L H : ℕ} (G : Grid s K D L H)
variable {G} {X c T J Y n k : ℕ} {M : Fin D → ℕ} {m : Fin D → Fin s → ℕ}


theorem root_of {p : ℕ} (pr : p.Prime) {i j} (hd : p ∣ G.q i * G.A.q j) :
    p ∣ G.root := by
  rw [G.root_iff pr,stock,mem_union]
  rcases pr.dvd_mul.mp hd with hd|hd
  · exact Or.inr (mem_biUnion.mpr ⟨i,mem_univ _,Nat.mem_primeFactors.mpr
      ⟨pr,hd,(G.positive _).ne'⟩⟩)
  exact Or.inl (mem_biUnion.mpr ⟨j,mem_univ _,Nat.mem_primeFactors.mpr
    ⟨pr,hd,(G.A.positive _).ne'⟩⟩)

theorem exact_power {a q y : ℕ} (ha : 0 < a) (h : q*y ≡ a [MOD a^2])
    (hc : a.Coprime q) : a ∣ y ∧ ∀ p : ℕ, p.Prime → p ∣ a → ¬a*p ∣ y := by
  refine ⟨hc.dvd_of_dvd_mul_left ((h.dvd_iff (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))).mpr
    (dvd_refl a)),?_⟩
  intro p hp hd hv
  have he : a*p ∣ a^2 := by rw [sq];exact Nat.mul_dvd_mul_left _ hd
  have ht := (h.dvd_iff he).mp (dvd_mul_of_dvd_right hv _)
  have := Nat.le_of_dvd ha ht
  exact this.not_gt (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt ha)

theorem Test.split (b : G.Budget c X T J) (w : G.Test c X J Y M n m)
    (h : G.Place X M) (i : Fin D) :
    ∃ r, m i G.A.r.c + (K+1) = c*M i*r ∧ (c*M i).Coprime r ∧
      Beyond Y r ∧ #r.primeFactors ≤ 300*(J+(K+1)+1) := by
  obtain ⟨x,u⟩ := w.rows
  let j := G.A.r.c
  let q := G.q i * G.A.q j
  let y := m i j + (K+1)
  have hy : 0 < y := by unfold y;omega
  have eq : n + G.focus i = q*y := by
    rw [focus,u.eval₂,← mul_assoc]
  have hv : q*y ≡ c [MOD c^2] := by
    rw [← eq]
    simpa only [focus,j,Nat.sub_self,add_zero] using (w.small_mod b (by omega : K < K+1) i j).of_dvd
      (Nat.dvd_factorial (pow_pos b.center _) b.square)
  have hm : q*y ≡ M i [MOD (M i)^2] := eq ▸ w.signals i
  have cx : c ≤ X := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) c).trans b.square
  have c₁ : c.Coprime q := by
    apply Nat.coprime_of_dvd'
    intro p pr hd hz
    exact ((G.small_stock b.cap pr (root_of pr hz)).not_ge
      ((Nat.le_of_dvd b.center hd).trans cx)).elim
  have c₂ : (M i).Coprime q := by
    apply Nat.coprime_of_dvd'
    intro p pr hd hz
    exact ((h.beyond i pr hd).2.1.not_ge (Nat.le_of_dvd G.root_pos (root_of pr hz))).elim
  have c₃ : c.Coprime (M i) := by
    apply Nat.coprime_of_dvd'
    intro p pr hd hz
    exact ((h.beyond i pr hz).1.not_ge ((Nat.le_of_dvd b.center hd).trans cx)).elim
  obtain ⟨hcy,hc'⟩ := exact_power b.center hv c₁
  obtain ⟨hmy,hm'⟩ := exact_power (h.far i).1 hm c₂
  obtain ⟨r,hr⟩ := c₃.mul_dvd_of_dvd_of_dvd hcy hmy
  have co : (c*M i).Coprime r := by
    apply Nat.coprime_of_dvd'
    intro p pr hd hz
    exfalso
    rcases pr.dvd_mul.mp hd with hd|hd
    · apply hc' p pr hd
      rw [hr,mul_assoc]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hz _)
    apply hm' p pr hd
    rw [hr,mul_comm c,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hz _)
  have sub : r.primeFactors ⊆ outside (G.modulus X M) y := by
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have hd : p ∣ y := by rw [hr]; exact dvd_mul_of_dvd_right dv _
    have hh := Nat.mem_primeFactors.mpr ⟨pr,hd,hy.ne'⟩
    refine mem_filter.mpr ⟨hh,fun he => ?_⟩
    have hno : ¬p ∣ c*M i := pr.coprime_iff_not_dvd.mp (co.symm.coprime_dvd_left dv)
    rcases pr.dvd_mul.mp he with h₁|h₁
    · rcases pr.dvd_mul.mp h₁ with h₂|h₂
      · exact u.retained (by omega : K < K+1) G.A.range i j hh ((G.root_iff pr).mp h₂)
      have he' : q*y ≡ c [MOD X.factorial] := by
        rw [← eq]
        simpa only [focus,j,Nat.sub_self,add_zero] using w.small_mod b (by omega : K < K+1) i j
      exact hno (dvd_mul_of_dvd_left ((he'.dvd_iff h₂).mp (dvd_mul_of_dvd_right hd _)) _)
    obtain ⟨l,_,hl⟩ := from_prod pr h₁
    have hpm := pr.dvd_of_dvd_pow hl
    have hi := (w.location h (by omega : K < K+1) G.A.range (i:=i) (j:=j) hh hpm).2.1
    exact hno (dvd_mul_of_dvd_right (hi.symm ▸ hpm) _)
  have rp : 0 < r := by
    by_contra! h'
    rw [hr,show r = 0 by omega,mul_zero] at hy
    omega
  exact ⟨r,hr,co,⟨rp,fun p hp => w.avoid _ (by omega) G.A.range i j p (sub hp)⟩,
    (card_le_card sub).trans (w.cost _ (by omega) i j)⟩

end Grid

end SignedPairs
