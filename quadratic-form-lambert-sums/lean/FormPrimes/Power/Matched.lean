module

public import FormPrimes.Power.Starting

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

variable {P S X Y : Finset ℕ} {r L n u v p k b j m t D M : ℕ}

def packet (X : Finset ℕ) := ∏ p ∈ X, p

theorem packet_dvd (hX : ∀ q ∈ X, Nat.Prime q) (hp : p.Prime) :
    p ∣ packet X ↔ p ∈ X := by
  rw [packet,Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp)]
  constructor
  · rintro ⟨q,hq,hd⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hX q hq)).mp hd]
  exact fun h => ⟨p,h,dvd_refl _⟩

theorem packet_product (hP : ∀ q ∈ P, Nat.Prime q) (hX : X ⊆ P) :
    PrimeProduct P (packet X) := by
  have hq := fun q h => hP q (hX h)
  exact ⟨prod_pos (fun q h => (hq q h).pos),fun p hp hd => hX ((packet_dvd hq hp).mp hd)⟩

theorem packet_exact (hX : ∀ q ∈ X, Nat.Prime q) (hp : p ∈ X)
    (hD : 0 < D) (ht : ¬p ∣ t) : Exact (packet X ^ (D-1)*t) p D := by
  have hh := hX p hp
  have he : ¬p ∣ packet (X.erase p) := by
    rw [packet_dvd (fun q h => hX q (mem_of_mem_erase h)) hh]
    simp
  have hx : packet X = p*packet (X.erase p) := (mul_prod_erase X id hp).symm
  rw [hx,mul_pow,mul_assoc]
  refine ⟨dvd_mul_right ..,fun hd => ?_⟩
  have hd' : p^(D-1)*p ∣ p^(D-1)*(packet (X.erase p)^(D-1)*t) := by
    rwa [← pow_succ,Nat.sub_add_cancel hD]
  exact (hh.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hh.pos _) hd')).elim
    (fun h => he (hh.dvd_of_dvd_pow h)) ht

structure Match (S : Finset ℕ) (M k : ℕ) where
  X : Finset ℕ
  Y : Finset ℕ
  left : X ⊆ S
  right : Y ⊆ S
  lsize : X.card = k
  rsize : Y.card = k
  diff : X ≠ Y
  agree : packet X ≡ packet Y [MOD M]

theorem match_exists (hM : 0 < M) (h : M < S.card.choose k) :
    Nonempty (Match S M k) := by
  have hc : (range M).card < (S.powersetCard k).card := by
    rwa [card_range,card_powersetCard]
  obtain ⟨X,hx,Y,hy,hd,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=fun x => packet x % M) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hM))
  obtain ⟨hX,hx'⟩ := mem_powersetCard.mp hx
  obtain ⟨hY,hy'⟩ := mem_powersetCard.mp hy
  exact ⟨⟨X,Y,hX,hY,hx',hy',hd,he⟩⟩

namespace Match
variable (R : Match S M k)

def plus (D u t : ℕ) := (packet R.X*u)^D*t

def minus (D u t : ℕ) := packet R.X^(D-1)*(packet R.Y*(u^D*t))

theorem congruent (hD : 0 < D) (u t : ℕ) :
    R.plus D u t ≡ R.minus D u t [MOD M] := by
  have he : R.plus D u t = packet R.X^(D-1)*(packet R.X*(u^D*t)) := by
    rw [plus,mul_pow,← mul_assoc,← pow_succ,Nat.sub_add_cancel hD,mul_assoc]
  rw [he]
  exact (R.agree.mul_right _).mul_left _

theorem different {g : ℕ → ℤ} (h : Orbit g P r L) (hs : S ⊆ P)
    (ht : 0 < t) (hc : ∀ p ∈ S, ¬p ∣ t) (hg : contribution g t = g t)
    (hn : g t ≠ 0) (hb : |g t| < (b:ℤ)^m) (hbp : 0 < b)
    (hu : PrimeProduct P u) (hu' : ∀ p ∈ R.X, ¬p ∣ u)
    (hl : R.plus (r*b^m) u t ≤ L) (hr : R.minus (r*b^m) u t ≤ L) :
    ¬(b:ℤ)^m ∣ contribution g (R.plus (r*b^m) u t) -
      contribution g (R.minus (r*b^m) u t) := by
  have hx := packet_product h.prime (R.left.trans hs)
  have hy := packet_product h.prime (R.right.trans hs)
  have h1 := h.center (hx.mul hu) ht (k:=b^m) hl
  rw [Nat.cast_pow,hg] at h1
  obtain ⟨p,hp,hp'⟩ := not_subset.mp (fun hxy : R.X ⊆ R.Y =>
    R.diff (eq_of_subset_of_card_le hxy (by rw [R.lsize,R.rsize])))
  have hpP := hs (R.left hp)
  have hp0 := h.prime p hpP
  have hd : ¬p ∣ packet R.Y*(u^(r*b^m)*t) := by
    intro hdiv
    rcases hp0.dvd_mul.mp hdiv with h'|h'
    · exact hp' ((packet_dvd (fun _ h' => h.prime _ (hs (R.right h'))) hp0).mp h')
    exact (hp0.dvd_mul.mp h').elim (fun h' => hu' p hp (hp0.dvd_of_dvd_pow h'))
      (hc p (R.left hp))
  have hl' : 0 < R.minus (r*b^m) u t :=
    Nat.mul_pos (pow_pos hx.1 _) (Nat.mul_pos hy.1 (Nat.mul_pos (pow_pos hu.1 _) ht))
  have h2 := h.forced (pow_pos hbp m) (singleton_subset_iff.mpr hpP) hl' hr
    (fun q hq => (mem_singleton.mp hq).symm ▸ packet_exact
      (fun _ h' => h.prime _ (hs (R.left h'))) hp
      (Nat.mul_pos h.period (pow_pos hbp m)) hd)
  rw [card_singleton,pow_one,Nat.cast_pow] at h2
  intro hdiv
  have h3 := dvd_sub (dvd_add hdiv h2) h1
  rw [sub_add_cancel,plus,sub_sub_cancel] at h3
  exact hb.not_ge (Int.le_of_dvd (abs_pos.mpr hn) (by
    rcases le_total 0 (g t) with hp|hp
    · rwa [abs_of_nonneg hp]
    rwa [abs_of_nonpos hp,dvd_neg]))

end Match
end PowerClasses
