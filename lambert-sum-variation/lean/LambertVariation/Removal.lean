module

public import LambertVariation.Linear

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

abbrev Vertex (k : ℕ) := Fin k × Bool
abbrev Copy (k : ℕ) := Fin k × (Fin k → Bool)

def copies (k : ℕ) : Finset (Copy k) := univ.filter fun a => a.2 a.1 = false
def count (k : ℕ) := (copies k).card

variable {k R : ℕ}

def lift (v : Fin k → Test (Fin k)) (a : Copy k) : Test (Vertex k) :=
  fun x => v a.1 (fun i => x (i,a.2 i))

def Ignores {α : Type} (v : Fin k → (Fin k → ℕ) → α) :=
  ∀ j x y, (∀ i, i ≠ j → x i = y i) → v j x = v j y

def Uniform (v : Fin k → Test (Fin k)) (R : ℕ) (η : ℝ) :=
  ∀ s ⊆ copies k, |mean R (∏ a ∈ s, lift v a)-1| ≤ η

/-- Finitary specialization of Conlon, Fox and Zhao, A relative Szemerédi theorem,
Definition 2.8 and Theorem 2.12. Edge j omits coordinate j. Both copies of the
omitted coordinate give the same edge, so we enumerate just the one marked false. -/
def Removal : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε →
  ∃ η : ℝ, 0 < η ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 0 < R →
    ∀ g v : Fin k → Test (Fin k), Ignores g → Ignores v →
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ v j x) → Uniform v R η →
      mean R (∏ j, g j) ≤ η →
      ∃ d : Fin k → (Fin k → ℕ) → Prop, Ignores d ∧
        (∀ x : Fin k → Fin R, ∃ j, d j (point x)) ∧
        ∀ j, mean R (fun x => g j x * mark (d j x)) ≤ ε

structure Pattern (k : ℕ) where
  u : Fin k → ℕ
  inj : Function.Injective u
  many : 3 ≤ k

namespace Pattern
variable (A : Pattern k) (t M z : ℕ)

def coeffAt (j i : Fin k) : ℤ := M*((A.u j:ℤ)-A.u i)
def intercept (j : Fin k) : ℤ := (t:ℤ) - M * (A.u j:ℤ)*z

def form (j : Fin k) : Linear (Fin k) := ⟨A.intercept t M z j, A.coeffAt M j⟩
def double (a : Copy k) : Linear (Vertex k) :=
  ⟨A.intercept t M z a.1,fun i => if a.2 i.1=i.2 then A.coeffAt M a.1 i.1 else 0⟩

def forms (a : Copy k) := (A.double t M z a).testAt

def onRows (w : Weight) (j : Fin k) : Test (Fin k) :=
  fun x => w ((A.form t M z j).testAt x)

theorem double_eq (a : Copy k) (x : Vertex k → ℕ) :
    (A.double t M z a).value x = (A.form t M z a.1).value (fun i => x (i,a.2 i)) := by
  simp only [Linear.value,double,form,Fintype.sum_prod_type,ite_mul,zero_mul,sum_ite_eq,
    mem_univ,ite_true]

theorem lifts (w : Weight) (a : Copy k) :
    lift (A.onRows t M z w) a = fun x => w (A.forms t M z a x) := by
  ext x
  rw [lift,onRows,forms,Linear.testAt,Linear.testAt,double_eq]

theorem ignores (w : Weight) : Ignores (A.onRows t M z w) := by
  intro j x y h
  simp only [onRows,Linear.testAt,Linear.value,form]
  congr 3
  refine sum_congr rfl fun i _ => ?_
  by_cases he : i=j
  · simp [he,coeffAt]
  rw [h i he]

def Clear (p : ℕ) :=
  ¬p ∣ M ∧ ∀ j i, i ≠ j → ¬ (p:ℤ) ∣ (A.u j:ℤ) - A.u i

theorem nonzero {p : ℕ} [Fact (Nat.Prime p)] (hp : A.Clear M p)
    (a : Copy k) (i : Fin k) (hi : i ≠ a.1) :
    (((A.double t M z a).a (i,a.2 i)):ZMod p) ≠ 0 := by
  simp only [double,ite_true,coeffAt,Int.cast_mul,Int.cast_natCast]
  exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff ..).mp hp.1)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hp.2 a.1 i hi))

theorem active {p : ℕ} [Fact (Nat.Prime p)] (hp : A.Clear M p) (a : Copy k) :
    ∃ i, ((A.double t M z a).a i:ZMod p) ≠ 0 := by
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr ((le_trans (by decide) A.many))
  obtain ⟨i,hi⟩ := exists_ne a.1
  exact ⟨_,A.nonzero t M z hp a i hi⟩

theorem separate {p : ℕ} [Fact (Nat.Prime p)] (hp : A.Clear M p)
    {a b : Copy k} (ha : a ∈ copies k) (hb : b ∈ copies k) (he : a ≠ b) :
    ∃ i, ((A.double t M z a).a i:ZMod p) ≠ 0 ∧ (A.double t M z b).a i = 0 := by
  by_cases h : b.1 = a.1
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show b.2 ≠ a.2 from
      fun h' => he (Prod.ext h h').symm)
    have hx : i ≠ a.1 := by
      rintro rfl
      exact hi (by rw [(mem_filter.mp ha).2,← h,(mem_filter.mp hb).2])
    exact ⟨_,A.nonzero t M z hp a i hx,by simp [double,hi]⟩
  · exact ⟨_,A.nonzero t M z hp a b.1 h,by simp [double,coeffAt]⟩

theorem channel {S : Finset ℕ} {s : Finset (Copy k)} (hs : s ⊆ copies k)
    (hf : Fit plain S) (h : ∀ p ∈ S, A.Clear M p) :
    Channel (hits (A.forms t M z)) s S := by
  refine ⟨hf,fun i _ p _ => (A.double t M z i).bound p,
    fun i _ p _ => (A.double t M z i).periodic p,?_,?_⟩
  · intro i _ p hp
    let : Fact (Nat.Prime p) := ⟨hf.primes _ hp⟩
    obtain ⟨a,ha⟩ := A.active t M z (h p hp) i
    exact (A.double t M z i).hit_one a ha
  · intro i hi j hj hij p hp
    let : Fact (Nat.Prime p) := ⟨hf.primes _ hp⟩
    obtain ⟨a,ha,hz⟩ := A.separate t M z (h p hp) (hs hi) (hs hj) hij
    obtain ⟨b,hb⟩ := A.active t M z (h p hp) j
    exact ((A.double t M z i).hit_two (A.double t M z j) a b ha hz hb).le

end Pattern
end LambertVariation.Mesh
