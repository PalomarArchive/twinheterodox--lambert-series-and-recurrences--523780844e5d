module

public import LambertVariation.RowCount

@[expose] public section
noncomputable section
namespace LambertVariation.Mirror
open Finset
open scoped Classical

variable {K H j N : ℕ}

structure Grid (K H N : ℕ) where
  pat : Mesh.Pattern N
  v : Fin N → ℕ
  alone : ∀ j ∈ Icc (K+1) H, Function.Injective (fun i => j*pat.u i+v i)
  few : ∀ j ∈ Icc 1 K, (K+1)^8*(univ.image (fun i => j*pat.u i+v i)).card ≤ N

def radix (K H : ℕ) := H*2^height K + ((2^height K)^2+(K+1)*2^height K) + 2

theorem rad_big (K H) : 1 < radix K H := by unfold radix;omega

theorem bounded (x : Table K) (i : Pos (height K) (copies K)) :
    (x i).val ≤ 2^height K := by
  exact Nat.le_trans (Nat.le_of_lt_succ (x i).isLt)
    (Nat.pow_le_pow_right (by decide) i.1.isLt)

theorem first_inj (K H : ℕ) : Function.Injective (first (K:=K) (radix K H)) := by
  have h (x : Table K) (i) : (x i).val < radix K H := by
    have hh := bounded x i
    have h' : 2^height K ≤ (K+1)*2^height K := Nat.le_mul_of_pos_left (2^height K) (Nat.succ_pos K)
    unfold radix;omega
  intro x y e
  have he := unpack (rad_big K H) (fun i => (x i).val) (fun i => (y i).val) (h x) (h y) e
  exact funext fun i => Fin.ext (congrFun he i)

theorem proj_inj (hj : j ∈ Icc (K+1) H) :
    Function.Injective (proj (K:=K) (radix K H) j) := by
  let f (x : Table K) (i : Pos (height K) (copies K)) := digit K (size i.1.val) j (x i)
  have h (x : Table K) (i) : f x i < radix K H := by
    have hh := bounded x i
    have ht : size i.1.val ≤ 2^height K := Nat.pow_le_pow_right (by decide) i.1.isLt
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul (mem_Icc.mp hj).2 hh)
      (Nat.add_le_add (Nat.pow_le_pow_left hh 2)
        (Nat.mul_le_mul_left (K+1) (le_trans (Nat.sub_le _ _) ht)))) (by unfold radix;omega)
  have he (x : Table K) : proj (radix K H) j x = pack (radix K H) (f x) :=
    (pack_linear _ j (fun i => (x i).val) (fun i => offset K (size i.1.val) (x i))).symm
  intro x y e
  rw [he,he] at e
  have he' := unpack (rad_big K H) _ _ (h x) (h y) e
  funext i
  apply Fin.ext
  rcases lt_trichotomy (x i).val (y i).val with hlt|heq|hgt
  · exact False.elim ((increasing (mem_Icc.mp hj).1 hlt
      (Nat.le_of_lt_succ (y i).isLt)).ne (congrFun he' i))
  · exact heq
  exact False.elim ((increasing (mem_Icc.mp hj).1 hgt
    (Nat.le_of_lt_succ (x i).isLt)).ne (congrFun he'.symm i))

def grid (K H : ℕ) : Grid K H (number K) :=
  let e := (Fintype.equivFin (Table K)).symm
  let R := radix K H
  { pat := ⟨first R ∘ e,(first_inj K H).comp e.injective,(dimensions K).1⟩
    v := second R ∘ e
    alone := fun _ hj => (proj_inj hj).comp e.injective
    few := by
      intro j hj
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (few R hj)
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact mem_image.mpr ⟨e i,mem_univ _,rfl⟩ }

end LambertVariation.Mirror
