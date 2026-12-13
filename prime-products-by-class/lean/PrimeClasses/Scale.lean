module

public import PrimeClasses.Assemble

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset PrimePowersLambert
open PrimeProducts (tower budget tower_step Node)
variable {ι : Type} [Fintype ι] {C : ι → Set ℕ} {U : Finset ι}

def amount (g : ℕ) := 2^(g^2)
def wall (g : ℕ) := amount g ^ 8
def span (g : ℕ) := 2*g^4
def scale (r g : ℕ) := 2^(r*g^3)

theorem size_scale (r g : ℕ) (hr : 0 < r) (hg : 8 ≤ g) :
    4 ≤ amount g ∧ amount g ≤ wall g ∧ wall g ≤ scale r g := by
  have h : 4 ≤ amount g := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ g^2 by nlinarith)
  refine ⟨h,Nat.le_self_pow (by decide) _,?_⟩
  unfold wall amount scale
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (show g^2*8 ≤ g^3 by rw [pow_succ g 2];exact Nat.mul_le_mul_left _ hg).trans (Nat.le_mul_of_pos_left _ hr)

theorem small_scale (g : ℕ) (hg : 8 ≤ g) (hc : 10*(span g+1) ≤ 2^g) :
    span g+1 ≤ amount g ∧ 12^g+1 ≤ amount g ∧ 4*g*g^4 ≤ amount g ∧
    (span g+1)*(10*(span g+1))^(2*g) ≤ wall g := by
  have h₁ : 2^g ≤ amount g := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
  have hj : span g+1 ≤ amount g := by omega
  have hs : 12^g < amount g := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 12 ≤ 2^4) g)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
  have hk : 4*g*g^4 ≤ amount g := by
    have h : 4*g ≤ 2^g := by
      unfold span at hc
      have := Nat.le_self_pow (by decide : 4 ≠ 0) g
      omega
    have h' : g^4 ≤ 2^g := by unfold span at hc;omega
    apply le_trans (Nat.mul_le_mul h h')
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  refine ⟨hj,hs,hk,?_⟩
  have hh : (10*(span g+1))^(2*g) ≤ amount g ^ 2 := by
    apply le_trans (Nat.pow_le_pow_left hc _)
    unfold amount
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  apply le_trans (Nat.mul_le_mul hj hh)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by unfold amount;positivity) (by decide)

theorem avoidance_budget (s j m i : ℕ) (hm : 4 ≤ m) (hs : s ≤ m)
    (hj : j+1 ≤ m) (hi : i ≤ m) : 4*(s*(j+1)*(i*(m*m))) ≤ m^8 := by
  have h := Nat.mul_le_mul hm (Nat.mul_le_mul (Nat.mul_le_mul hs hj) (Nat.mul_le_mul_right (m*m) hi))
  exact h.trans ((by ring : m*(m*m*(m*(m*m))) = m^6).le.trans
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem design (g r T H : ℕ) (w u : ι → ℕ)
    (s : Supply C U (wall g) (scale r g) (amount g)) (sep : separated C) (hp : primesOnly C)
    (hr : 0 < r) (hg : 8 ≤ g) (hr' : 36*r ≤ g) (hi : Fintype.card ι ≤ amount g)
    (hc : 10*(span g+1) ≤ 2^g) (hH : 0 < H) (hh : H ≤ amount g) (ht : span g ≤ T)
    (hU : ∀ i, 0 < w i ↔ i ∈ U) (ht' : ∀ i, T^w i ≤ amount g) (hc' : counts C H = u) :
    ∃ (S : Finset Node) (c : Node) (m : Node → ℕ), S.card = 12^g ∧ c ∈ S ∧
      bounded (4*g) S ∧ (∀ k, 0 < k → k ≤ 4*g → balanced k S) ∧
      Window C S c (4*g) (span g) (tower (scale r g) 32) m ∧
      Tuned w u (counts C (m c+(4*g+1))) T := by
  let B := 10*(span g+1)
  obtain ⟨S,hs,hb,_,ha,hu⟩ := configuration g (span g) B (by omega) le_rfl
  obtain ⟨c,hc₀⟩ := card_pos.mp (hs ▸ (by positivity : 0 < 12^g) : 0 < S.card)
  obtain ⟨hm,hd,hv⟩ := size_scale r g hr hg
  obtain ⟨hj,hs',hk,hb'⟩ := small_scale g hg hc
  have h₁ : 4*g < span g := by
    have := Nat.pow_le_pow_right (by omega : 0 < g) (by decide : 2 ≤ 4)
    unfold span
    nlinarith
  have h₂ : (scale r g)^36 ≤ 2^(g^4) := by
    unfold scale
    rw [← pow_mul,pow_succ g 3]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_left (g^3) hr']
  have h₃ : H+span g ≤ 2^(g^4) := by
    have h₄ := Nat.pow_le_pow_right (by omega : 0 < g) (by decide : 2 ≤ 4)
    have h₅ : amount g * amount g ≤ 2^(g^4) := by
      unfold amount
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left (g^2) (show 2 ≤ g^2 by nlinarith)])
    nlinarith
  have h₆ : Fintype.card ι * amount g ≤ scale r g := by
    apply le_trans (Nat.mul_le_mul_right _ hi)
    rw [← sq]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 8)).trans hv
  obtain ⟨m,hw,htune⟩ := design_array s sep hp S c hc₀ (4*g) (span g) (g^4) (B^(2*g)) H w u
    hb hu h₁ (by omega) hb' (by omega) (by omega) hv h₆ (by omega)
    (avoidance_budget _ _ _ _ hm (by omega) hj hi) h₂ hk hH (by omega) h₃ le_rfl ht hU ht' hc'
  exact ⟨S,c,m,hs,hc₀,hb,ha,hw,htune⟩

end PrimeClasses
