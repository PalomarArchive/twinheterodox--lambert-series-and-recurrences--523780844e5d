module

public import LambertThree.Tower

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs
open scoped Classical

variable {K H B C : ℕ}

theorem room_all (hk : 256 ≤ K) (hh : H+1 ≤ 2^K) (hb : B = (H+1)^(K*K))
    (hc : C = B + Middle.width K B H) : Width K H B C (tower K) := by
  have h : 2 ≤ K := by omega
  have hv : Room K 1 (H+1) := by simpa [Room]
  have v : Room K 1 H := hv.down (Nat.le_succ ..)
  have hs : K*K ≤ K^2 := by rw [sq]
  have u : Room K 3 B := hb.symm ▸ hv.power hs
  have a := Room.one K 1
  have h2 := Room.small (show 2 ≤ K by omega)
  have h4 := (Room.small (show 4 ≤ K by omega)).mul u h
  have h8 := (Room.small (show 8 ≤ K by omega)).mul u h
  have l := (v.add (a.mul u h) h).mul h4 h
  have r := (h4.mul (v.add (a.mul h8 h) h) h).add
    (((h2.mul u h).mul a h).mul h4 h) h
  have hr : Room K 10 (Middle.radix B H) :=
    ((h2.add h4 h).add (l.add r h) h).mono h (by decide)
  have hw : Room K 13 C := by rw [hc];exact u.add (hr.power hs) h
  have cell : Room K 14 (16*C) := (Room.small (show 16 ≤ K by omega)).mul hw h
  have hf : Room K 3 (Fintype.card (First K K)) := by
    simpa [First,Rows,Pos] using h2.power hs
  have hg : Room K 6 (Fintype.card (Second K K B)) := by
    simpa [Second,Rows,Pos] using h4.power hs
  have hp : Room K 7 (Fintype.card (First K K × Second K K B)) := by
    rw [Fintype.card_prod];exact hf.mul hg h
  have ht : Room K 18 (Fintype.card (Box.Third K C)) := by
    simpa [Box.Third,Box.Cube,Rows,Pos] using (cell.mul (cell.mul cell h) h).power hs
  have hall : Room K 19 (Fintype.card (Row K B C)) := by
    unfold Row;rw [Fintype.card_prod];exact hp.mul ht h
  have upper {n x : ℕ} (hx : Room K n x) (hn : n ≤ 22) : x ≤ tower K := hx.mono h hn
  have hk' := Room.small (le_refl K)
  refine ⟨upper (Room.small (show 8 ≤ K by omega)) (by decide), upper v (by decide),
    upper (hk'.mul hk' h) (by decide), upper (cell.add a h) (by decide),
    upper hf (by decide),upper hg (by decide),upper hp (by decide),upper ht (by decide),
    upper hall (by decide),?_⟩
  unfold Frame.Pos;rw [Fintype.card_prod,Fintype.card_fin]
  exact upper (hall.mul (v.down (Nat.sub_le H K)) h) (by decide)

end LambertThree
