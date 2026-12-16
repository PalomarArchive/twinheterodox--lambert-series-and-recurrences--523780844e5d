module

public import SignedPairs.Split
public import SignedPairs.Products
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords PrimeWords.Screen
namespace Grid

variable {s K D L H : ℕ} (G : Grid s K D L H)

def cells (j : Fin s) (l : Fin K) :=
  univ.image (G.window.proj (G.A.shift (l.val+1) j))

abbrev Slots := Σ j : Fin s, Σ l : Fin K, ↥(G.cells j l)

theorem slot_bound : 4^L*Fintype.card G.Slots ≤ s*K*(3^L*D) := by
  simp only [Slots,Fintype.card_sigma,Fintype.card_coe,mul_sum]
  have h (j : Fin s) (l : Fin K) : 4^L * #(G.cells j l) ≤ 3^L*D := by
    have he := G.many (l.val+1) (by omega) l.isLt j
    unfold Panel.small at he
    rw [Fintype.card_fin] at he
    exact he
  apply (sum_le_sum fun (j : Fin s) _ => sum_le_sum fun l _ => h j l).trans
  simp [mul_assoc]

def record (f : ℕ → ℤ) (b n : ℕ) (p : G.Slots) : ZMod (b^K) :=
  ↑(cross f (G.A.q p.1)
    (n + (G.b*G.A.shift (p.2.1.val+1) p.1 + G.B.factorial*p.2.2.val)))

theorem collision {b : ℕ} (hb : 2 ≤ b) (hd : 0 < D)
    (small : (b*K)*(s*K)*3^L < 4^L)
    (f : ℕ → ℤ) (n : (Fin D → Bool) → ℕ) :
    ∃ u v : Fin D → Bool, ∃ i, u i ≠ v i ∧
      G.record f b (n u) = G.record f b (n v) := by
  classical
  have : NeZero b := ⟨by omega⟩
  have hc : b*K*Fintype.card G.Slots < D := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4^L from Nat.zero_le _)
    rw [mul_left_comm]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ G.slot_bound)
    simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right small hd
  by_contra! h
  let g := fun u => G.record f b (n u)
  have hg : Function.Injective g := by
    intro u v he
    exact funext fun i => Classical.byContradiction fun hi => h u v i hi he
  have hv := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card] at hv
  have hw := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le (K*Fintype.card G.Slots)
  rw [← pow_mul] at hv
  rw [← pow_mul,← mul_assoc] at hw
  exact (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) hc).not_ge (hv.trans hw)

variable {G} {f : ℕ → ℤ} {b n n' k : ℕ} {x x' : Fin D → ℕ}
  {m m' : Fin D → Fin s → ℕ}

theorem match_cell (he : G.record f b n = G.record f b n') (hk : 0 < k)
    (ht : k ≤ K) (i j) :
    ((cross f (G.A.q j) (n+G.rho k i j) : ℤ) : ZMod (b^K)) =
      ↑(cross f (G.A.q j) (n'+G.rho k i j)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let p : Fin K := ⟨l,ht⟩
  let e : ↥(G.cells j p) := ⟨_,mem_image_of_mem _ (mem_univ i)⟩
  rw [rho,G.eq_shift]
  exact congrFun he ⟨j,p,e⟩

theorem Rows.delete (w : G.Rows n x m) (hf : Supported f) (hk : 0 < k) (ht : k ≤ H)
    (i j) :
    contribution f (m i j+k) = contribution f (x i+G.A.shift k j) -
      contribution f (G.A.q j) - cross f (G.A.q j) (n+G.rho k i j) +
        cross f (G.A.q j) (G.q i) + cross f (G.A.q j) (G.A.q j) := by
  have he : contribution f (x i + G.A.shift k j) =
      contribution f (G.A.q j) + contribution f (m i j+k) +
        cross f (G.A.q j) (m i j+k) := by
    rw [(w.start i).eval,hf.product (G.A.positive _) (by omega) (w.firstFree hk ht i j)]
  rw [he,rho,w.eval,cross_split f (w.secondFree (G.A.shift_pos k hk j)
    (G.A.shift_bound ht _) i) (G.positive _) (Nat.add_pos_right _ (G.A.shift_pos k hk j)),
    (w.start i).eval]
  have hz : cross f (G.A.q j) (G.A.q j * (m i j+k)) =
      cross f (G.A.q j) (G.A.q j) + cross f (G.A.q j) (m i j+k) :=
    cross_split f (w.firstFree hk ht i j) (G.A.positive _) (by omega) _
  rw [hz]
  ring

end Grid

end SignedPairs
