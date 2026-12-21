module

public import FormPrimes.Power.TailContent

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


variable {m n J H v p i j e K : ℕ} {Z : ℝ} {P : Finset ℕ}

def shifts (v m n J H : ℕ) :=
  ((Iic J ×ˢ Iic (n*J)) ×ˢ Icc (J+1) H).image fun x =>
    (location 0 v m x.1.1 x.2 x.1.2).natAbs

theorem shifts_card (v m n J H : ℕ) :
    (shifts v m n J H).card ≤ (J+1)*(n*J+1)*H := by
  apply card_image_le.trans
  simp only [card_product,Nat.card_Iic,Nat.card_Icc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem shift_size (hm : m ≤ J) (hj : j ≤ J) (hi : J < i) (hi' : i ≤ H)
    (hv : 0 < v) (he : e ≤ n*J) :
    (location 0 v m j i e).natAbs ≤ v^(n*J)*J+H := by
  have h₁ : ((j:ℤ)-m).natAbs ≤ J := by omega
  have h₂ : ((i:ℤ)-j).natAbs ≤ H := by omega
  rw [location,Nat.cast_zero,zero_add,add_sub_assoc]
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_right hv he) h₁) h₂

theorem shift_budget (hp : P ⊆ window Z) (hz : 1 < Z)
    (hm : m ≤ J) (hv : 0 < v) (hc : ∃ p, clearAt m J (n*J) H v p)
    (hK : ((v^(n*J)*J+H:ℕ):ℝ) ≤ Z^K) :
    (marked P (shifts v m n J H)).card ≤ (J+1)*(n*J+1)*H*K := by
  refine (budget_mark hp hz ?_).trans (Nat.mul_le_mul_right _ (shifts_card ..))
  intro x hx
  obtain ⟨⟨⟨j,e⟩,i⟩,hh,rfl⟩ := mem_image.mp hx
  simp only [mem_product,mem_Iic,mem_Icc] at hh
  obtain ⟨⟨hj,he⟩,hi,hi'⟩ := hh
  refine ⟨Int.natAbs_pos.mpr ?_,(Nat.cast_le.mpr (shift_size hm hj hi hi' hv he)).trans hK⟩
  obtain ⟨p,hp'⟩ := hc
  exact fun h => hp' j e i hj he hi hi' (h.symm ▸ dvd_zero _)

theorem without_shifts (hp : p ∈ P \ marked P (shifts v m n J H)) :
    clearAt m J (n*J) H v p := by
  intro j e i hj he hi hi' hd
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  apply hb (marks _ ha (Int.natCast_dvd.mp hd))
  exact mem_image.mpr ⟨((j,e),i),by simp [hj,he,hi,hi'],rfl⟩

theorem start_size {z : ℕ} (hv : 0 < v) (hj : j ≤ J) (he : e ≤ n*J) :
    startAt z v m j e+H ≤ v^(n*J)*(z+J)+H :=
  Nat.add_le_add_right ((Nat.sub_le _ _).trans (Nat.mul_le_mul (Nat.pow_le_pow_right hv he)
    (Nat.add_le_add (Nat.sub_le z m) hj))) _

end PowerClasses
