module
public import FixedShifts.Many

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Finset

def depth (k : ℕ) := k^2
def width (k : ℕ) := 2^(5*k)
def size (k : ℕ) := 2^(8*k)
def group (k r : ℕ) : Finset ℕ :=
  if r = 1 then range (size k)
  else ((Icc 1 (width k)) ×ˢ (Icc ((r-1)*depth k) (r*depth k))).image
    (fun b => b.1*b.2)

variable {k r t j : ℕ}

theorem narrow (k : ℕ) : width k * (depth k+1) ≤ size k := by
  have h : k < 2^k := Nat.lt_two_pow_self
  have hs : k^2 < (2^k)^2 := Nat.pow_lt_pow_left h (by decide)
  unfold width size depth
  rw [show 8*k=5*k+k*2+k by omega,pow_add _ _ k,pow_add _ (5*k),pow_mul 2 k 2]
  exact (Nat.mul_le_mul_left _ hs).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem grid (k : ℕ) : Groups (size k) (group k) := by
  constructor
  · intro r hr
    unfold group
    split
    · simp
    refine card_image_le.trans ?_
    rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel]
    rw [Nat.sub_mul,one_mul]
    have h := Nat.le_mul_of_pos_left (depth k) hr
    exact (Nat.mul_le_mul_left _ (by omega : r*depth k+1-(r*depth k-depth k) ≤ depth k+1)).trans
      (narrow k)
  intro r hr x hx
  unfold group at hx
  split at hx
  · have h := mem_range.mp hx
    exact le_trans (by omega : x ≤ 2*size k) (Nat.le_mul_of_pos_right _ hr)
  obtain ⟨⟨t,j⟩,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hb
  calc
    t*j ≤ width k*(r*depth k) := Nat.mul_le_mul (mem_Icc.mp h₁).2 (mem_Icc.mp h₂).2
    _ = width k*depth k*r := by ring
    _ ≤ 2*size k*r := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
      ((narrow k).trans (by omega)))

theorem small_index (ht : t ≤ width k) (hj : j ≤ depth k) : t*j < size k := by
  have hw : 0 < width k := by unfold width; positivity
  exact lt_of_le_of_lt (Nat.mul_le_mul ht hj)
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hw) (narrow _))

theorem pair_in_group (ht : t ∈ Icc 1 (width k)) (hj : (r-1)*depth k ≤ j)
    (hu : j ≤ r*depth k) : t*j ∈ group k r := by
  unfold group
  split
  · rename_i he
    rw [he,one_mul] at hu
    exact mem_range.mpr (small_index (mem_Icc.mp ht).2 hu)
  exact mem_image.mpr ⟨(t,j),mem_product.mpr ⟨ht,mem_Icc.mpr ⟨hj,hu⟩⟩,rfl⟩

theorem tail_rate (hk : 2000 ≤ k) (hr : 2 ≤ r) (hj : (r-1)*depth k ≤ j) :
    2 * rate (8*k) r ≤ j := by
  have hl : 2000*k ≤ depth k := by unfold depth; rw [sq]; gcongr
  have h₁ : 2000*k + 2000*(r-2) ≤ (r-1)*depth k := by
    rw [show r-1=1+(r-2) by omega,add_mul,one_mul]
    exact Nat.add_le_add hl (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
  unfold rate
  have ht : r-2+2=r := Nat.sub_add_cancel hr
  linarith only [h₁,hj,ht,hk]

def firstBound (k : ℕ) := 2^rate (8*k) 1

structure Popular (k W U : ℕ) : Prop where
  initial : ∀ x < size k, #(U+x).divisors ≤ penalty W x * firstBound k
  tail : ∀ t ∈ Icc 1 (width k), ∀ j, depth k ≤ j →
    #(U+t*j).divisors ≤ 2^(j/2)

theorem popular {W U : ℕ} (hk : 2000 ≤ k) (hf : ∀ r, 0 < r → ∀ x ∈ group k r,
    #(U+x).divisors ≤ penalty W x * 2^rate (8*k) r) : Popular k W U := by
  constructor
  · intro x hx
    exact hf 1 (by decide) x (by simpa [group] using hx)
  intro t ht j hj
  have hp : 0 < depth k := by unfold depth; positivity
  let r := j / depth k + 1
  have hr : 2 ≤ r := Nat.succ_le_succ (Nat.div_pos hj hp)
  have hl : (r-1)*depth k ≤ j := Nat.div_mul_le_self _ _
  have hu : j ≤ r*depth k := by
    unfold r
    rw [add_mul,one_mul]
    have := Nat.mod_add_div j (depth k)
    have := Nat.mod_lt j hp
    rw [mul_comm (j / depth k)]
    omega
  have h := hf r (by omega) _ (pair_in_group ht hl hu)
  have ht' : 0 < t := (mem_Icc.mp ht).1
  have hj' : 0 < j := hp.trans_le hj
  rw [penalty, ite_eq_right (Nat.mul_pos ht' hj').ne', one_mul] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by have := tail_rate hk hr hl; omega))

end FixedShifts.Screen
