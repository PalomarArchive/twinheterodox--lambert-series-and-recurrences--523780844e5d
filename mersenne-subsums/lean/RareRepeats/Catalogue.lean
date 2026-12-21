module

public import RareRepeats.Cell

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Filter
variable {n i j N : ℕ}

def Ready (L : ℕ → Prop) := ∀ᶠ N : ℕ in atTop, ∃ s, Grid N s ∧ ∀ i ∈ s, L i

def catalogue (p : ℕ → Prop) (k : ℕ) :=
  ∃ n i : ℕ, i < 4000*n ∧ select p n i = k

theorem Level.spread (h : Level N n) (p : ℕ → Prop) (ij : i < j) :
    select p n i < select p n j ∧ N ≤ 10000*n*(select p n j - select p n i) := by
  have hb := Nat.mul_le_mul_right (width n) (show i+1 ≤ j from ij)
  rw [add_mul,one_mul] at hb
  have hl := (select_range p n i).2
  have hu := (select_range p n j).1
  unfold base at hl hu
  have hw := h.long
  have he : width n ≤ 2*(select p n j-select p n i) := by omega
  have hx := h.hi
  rw [pow_succ] at hx
  refine ⟨by omega,?_⟩
  linarith only [hx,h.lower,Nat.mul_le_mul_left n he,
    Nat.zero_le (n*(select p n j - select p n i))]

theorem ready_of_filled {p : ℕ → Prop} (hf : ∀ᶠ n in atTop, Filled p n)
    {L : ℕ → Prop} (hin : ∀ k, p k → catalogue p k → L k) : Ready L := by
  filter_upwards [levels.eventually hf,levels.eventually rows,eventually_ge_atTop 1]
    with N hf hr hn
  let n := Nat.log 2 N
  have h : Level N n := ⟨hr,Nat.pow_log_le_self _ (by omega),Nat.lt_pow_succ_log_self (by decide) _⟩
  let v := fun i => select p n (offset N n + i)
  have sp (i j : ℕ) (ij : i < j) : v i < v j ∧ N ≤ 10000*n*(v j-v i) :=
    h.spread p (Nat.add_lt_add_left ij _)
  have hs : StrictMono v := fun i j ij => (sp i j ij).1
  refine ⟨(range n).image v,⟨?_,?_,?_⟩,?_⟩
  · rw [card_image_of_injective _ hs.injective,card_range]
  · intro i hi j hj hij
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    exact (sp a b (hs.lt_iff_lt.mp hij)).2
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨l,u,_⟩ := h.place (mem_range.mp ha)
    obtain ⟨hl,hu⟩ := select_range p n (offset N n+a)
    unfold Window v
    omega
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨_,_,l,u⟩ := h.place (mem_range.mp ha)
  exact hin _ (select_ok hf l) ⟨n,_,u,rfl⟩

theorem ready_square : Ready IsSquare :=
  ready_of_filled (rows.mono fun _ hr => square_fill hr) (fun _ h _ => h)

theorem ready_prime (hp : PrimeEstimate) : Ready Nat.Prime :=
  ready_of_filled ((rows.and (Mesh.plenty hp)).mono fun _ h => prime_fill h.1 h.2) (fun _ h _ => h)

def common := catalogue Nat.Prime

theorem ready_common (hp : PrimeEstimate) : Ready common :=
  ready_of_filled ((rows.and (Mesh.plenty hp)).mono fun _ h => prime_fill h.1 h.2) (fun _ _ h => h)

end Trial
end RareRepeats
