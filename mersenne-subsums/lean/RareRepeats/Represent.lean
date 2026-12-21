module

public import RareRepeats.Infinite

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

def Repeats (L : ℕ → Prop) :=
  ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ x : ℝ, 0 < x → x < ε →
    ∃ a b : ℕ → Bool, Endless a ∧ x = subsum a + subsum b ∧ Rare b ∧
      (∀ i, b i = true → a i = true ∧ L i) ∧
        ∀ i j, b i = true → b j = true → i < j → (i:ℝ)^(1+δ) < j

open Trial RareRepeats.Path Filter

def emptyBits : ℕ → Bool := fun _ => false

theorem empty_start (P : Plan) {h : ℕ} {x : ℝ} (hs : ReadyFrom P.d P.L h) (hx : Live h x) :
    Valid P x ⟨h,emptyBits,emptyBits⟩ := by
  exact ⟨hs,by simpa [Path.rest,partialSum,emptyBits,digit,tab,cost,Path.take] using hx⟩

theorem representations {L : ℕ → Prop} (hp : PrimeEstimate) (hl : Ready L) : Repeats L := by
  obtain ⟨d,hd,h⟩ := available hp
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((h L hl).and (eventually_ge_atTop 40))
  have hs : ReadyFrom d L n := ⟨(hn n le_rfl).2,hd,fun N hN => (hn N hN).1⟩
  refine ⟨1/d,R n,by positivity,(qp n).trans (rgt n),?_⟩
  intro x hx hu
  let u := repeatRule d L x
  have hv := empty_start (repeatPlan d L) hs (show Live n x from ⟨hx,hu.le⟩)
  let v := u.run hv emptyBits
  have hc : v.Clear := u.clear hv _ (fun _ => rfl)
  exact ⟨v.a,v.b,v.forever hc,v.repeat_eq,v.rare hc,fun _ h => v.copy hc h,
    fun _ _ hi hj hij => (v.copy_jump hc hi hj hij).real hd⟩
end RareRepeats
